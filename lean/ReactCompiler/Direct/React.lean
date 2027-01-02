import ReactCompiler.Direct.Link

/-!
# What stands for something of React

A module gets React by `import`, or by `require("react")`. In a page that a bundler made React is there itself: each of its modules is a function that fills an object, as in
`exports.useState = function (x) { … }`, and the names of these properties are what no minifier changes. Around them are helpers of the bundler: one that calls such a function once, and one that makes
the object look like a module.

`imported` finds all of this, and gives the program without it: with one import for each thing of React that is used, under a name that nothing else has. So `React.useState`, `(0, r.useState)`,
`n().useState` and `h` after `const { useState: h } = React` are all `useState`.
-/

namespace ReactCompiler.Direct

open Facts.Syntax
open Std (HashMap HashSet)
open Code.Scopes (boundIn boundInAll)

def isJsxModule (m : String) : Bool := m == "react/jsx-runtime" || m == "react/jsx-dev-runtime"

/-- What `direct/index.js` has of each module of React, under the same name. -/
def has (m : String) : List String :=
  if m == "react" then ["useState", "useReducer", "useRef", "useMemo", "useCallback", "useEffect", "useLayoutEffect", "useInsertionEffect", "useContext", "createContext", "memo", "Fragment",
    "StrictMode", "createElement", "cloneElement", "isValidElement", "Children", "createRef", "forwardRef", "Component", "PureComponent", "useImperativeHandle", "useSyncExternalStore", "useId",
    "useDebugValue", "startTransition", "use", "version"]
  else if m == "react-dom" then ["createPortal", "flushSync", "unstable_batchedUpdates", "version"]
  else if m == "react-dom/client" then ["createRoot"]
  else if m == "react/compiler-runtime" then ["c"]
  else if isJsxModule m then ["jsx", "jsxs", "jsxDEV", "Fragment"]
  else []

def isReact (m : String) : Bool := !(has m).isEmpty

/-- One of the exports of a module of React, or all of that module. -/
structure OfReact where
  module_ : String
  name : Option String
deriving DecidableEq

/-! ## The modules of React in a bundle -/

/-- What a function does to properties of something, as `exports.useState = …`. What the functions within it do doesn't count. -/
def setIn (f : Func) : List (String × String × Expr) := Code.Entry.ownIn (fun
  | .assign none (.target (.member (.name o) false (.name k))) e => [(o, k, e)]
  | _ => []) f

/-- The names of properties in some code, and its texts. -/
partial def wordsVisit (_ : Unit) : Visit (StateM (HashSet String)) where
  expr e := do
    match e with
    | .str s | .template [s] [] => modify (·.insert (Facts.Source.toText s))
    | .member _ _ (.name k) => modify (·.insert k)
    | .object ps => for p in ps do if let .value (.name k) _ := p then modify (·.insert k)
    | _ => pure ()
    (wordsVisit ()).inExpr e
  stmt s := (wordsVisit ()).inStmt s
  stmts ss := ss.mapM (wordsVisit ()).stmt
  target e := do
    if let .member _ _ (.name k) := e then modify (·.insert k)
    (wordsVisit ()).inTarget e

def wordsIn (f : Func) : HashSet String := (((wordsVisit ()).func f).run {}).2

/-- The module of React that a function is, going by the properties that it sets. Another library can set some of the same ones, and has none of React's own texts. A bundler leaves out properties that
nobody reads, so there are only a few here. -/
def moduleOfReact? (f : Func) (sets : List (String × String × Expr)) : Option String :=
  let of (xs : List String) : Bool := (sets.map (·.1)).eraseDups.any fun o => xs.all fun x => sets.any fun (o', x', _) => o' == o && x' == x
  let known : List (String × List String × String) := [("react", ["useState", "createElement", "Component"], "react.transitional.element"),
    ("react/jsx-runtime", ["jsx", "jsxs"], "react.transitional.element"), ("react/jsx-dev-runtime", ["jsxDEV", "Fragment"], "react.fragment"),
    ("react-dom/client", ["createRoot"], "react.transitional.element"), ("react-dom", ["createPortal"], "react.portal"),
    ("react/compiler-runtime", ["c"], "useMemoCache"), ("scheduler", ["unstable_scheduleCallback", "unstable_now"], "unstable_now")]
  (known.find? fun (_, xs, word) => of xs && (word == "unstable_now" || (wordsIn f).contains word)).map (·.1)

/-- What is known so far. -/
structure Origins where
  /-- The names that stand for something of React. -/
  its : HashMap String OfReact := {}
  /-- The functions that give a module of React when they're called. -/
  gives : HashMap String String := {}
  /-- webpack has modules in an object, and a function that gets the key of one: `n(540)`. -/
  table : HashMap String String := {}
  /-- The names of such functions. -/
  requires : HashSet String := {}
  /-- The functions that make something like a module of what they get, and nothing else: `__toESM`, `getDefaultExportFromCjs`, `_mergeNamespaces`, `n.n`. -/
  helpers : HashSet String := {}
  /-- The version of a React that is in the program. -/
  version : Option String := none

/-- The function with a module in it: `require_react = wrap((exports, module) => { … })`, or with the path of the file, `wrap({ "react/index.js"(exports, module) { … } })`. -/
def inner? : Expr → Option Func
  | .func f | .call _ false [.expr (.func f)] | .call _ false [.expr (.object [.method _ .method f])] | .call _ false [.expr (.object [.value _ (.func f)])] => some f
  | _ => none

def keyText? : Expr → Option String
  | .num n => some (numberName n)
  | .str s | .template [s] [] => some (Facts.Source.toText s)
  | _ => none

mutual

/-- What an expression stands for. -/
partial def Origins.find (o : Origins) : Expr → Option OfReact
  | .name x => o.its[x]?
  | .seq [.num _, e] => o.find e
  | .member e false (.name x) => match o.find e with
    | some ⟨m, none⟩ => some <| if x == "default" then ⟨m, none⟩ else if x == "__COMPILER_RUNTIME" then ⟨"react/compiler-runtime", none⟩ else ⟨m, some x⟩
    | _ => none
  -- `React.use || shim` is for other versions
  | .binary .or e _ | .binary .coalesce e _ => match o.find e with
    | some ⟨m, some x⟩ => if (has m).contains x then some ⟨m, some x⟩ else none
    | w => w
  | .call f false args => match f, args with
    | .name "require", [.expr (.str m)] | .name "__require", [.expr (.str m)] => let m := Facts.Source.toText m; if isReact m then some ⟨m, none⟩ else none
    | _, _ => (o.givenBy f).map (⟨·, none⟩) <|> (match args with
      | [] => (o.find f).filter (·.name.isNone) -- webpack's `n.n(React)` is a function that gives `React`
      | [.expr k] => match f with
        | .name x => if o.requires.contains x then (keyText? k).bind fun k => (o.table[k]?).map (⟨·, none⟩) else none
        | _ => none
      | _ => none) <|> if !(match f with | .name x => o.helpers.contains x | .member (.name _) false (.name k) => o.helpers.contains ("." ++ k) | _ => false) then none else
        (args.flatMap fun | .expr (.array is) => is | i => [i]).findSome? fun | .expr e => (o.find e).filter (·.name.isNone) | _ => none
  | _ => none

/-- The module that a function gives when it's called. -/
partial def Origins.givenBy (o : Origins) : Expr → Option String
  | .name x => o.gives[x]?
  | e => match e, inner? e with
    | .func _, _ => none -- one that isn't wrapped has a name
    | _, some f => o.moduleIn (setIn f) f
    | _, none => none

/-- The module that a function with these assignments is: one of React itself, or one that exports such a module. -/
partial def Origins.moduleIn (o : Origins) (sets : List (String × String × Expr)) (f : Func) : Option String :=
  if sets.isEmpty then none else
    moduleOfReact? f sets <|> sets.findSome? fun (_, k, e) => if k == "exports" then ((o.find e).filter (·.name.isNone)).map (·.module_) else none

end

/-! ## What each name gets -/

/-- All values that a name gets somewhere, and nothing for one that isn't written out. A property that gets a function is there with a dot. -/
partial def valuesVisit (_ : Unit) : Visit (StateM (HashMap String (List (Option Expr)))) where
  expr e := do
    match e with
    | .func f => params f
    | .assign none (.target (.name x)) e => gets x e
    | .assign none (.target (.member (.name _) false (.name k))) (.func f) => gets ("." ++ k) (some (.func f))
    | .assign _ p _ => none_ (boundIn p)
    | .update _ _ (.name x) => gets x none
    | _ => pure ()
    (valuesVisit ()).inExpr e
  stmt s := do
    match s with
    | .func f => params f; for x in f.name.toList do gets x (some (.func f))
    | .class_ c => for x in c.name.toList do gets x (some (.class_ c))
    | .decl _ ds => for d in ds do match d with
      | .slot (.target (.name x)) (some e) => gets x e
      | .slot (.target (.name _)) none | .hole => pure ()
      | .slot p _ => none_ (boundIn p)
    | .forIn (.decl _ p _) .. | .forOf _ (.decl _ p _) .. | .forIn (.assign p) .. | .forOf _ (.assign p) .. => none_ (boundIn p)
    | .try_ _ (some h) _ => none_ (h.param.elim [] boundIn)
    | _ => pure ()
    (valuesVisit ()).inStmt s
  stmts ss := ss.mapM (valuesVisit ()).stmt
  target e := (valuesVisit ()).inTarget e
where
  gets (x : String) (e : Option Expr) : StateM (HashMap String (List (Option Expr))) Unit := modify fun m => m.insert x (e :: (m[x]?).getD [])
  none_ (xs : List String) : StateM (HashMap String (List (Option Expr))) Unit := for x in xs do gets x none
  params (f : Func) : StateM (HashMap String (List (Option Expr))) Unit := none_ (boundInAll f.params ++ f.rest.elim [] boundIn)

def valuesIn (ss : List Stmt) : HashMap String (List (Option Expr)) := ((ss.mapM (valuesVisit ()).stmt).run {}).2

/-- The simple names that an object pattern gives to properties, when it has nothing else. -/
def namesOf? : Pattern → Option (List (String × String))
  | .object ps none => ps.mapM fun | .mk (.name k) (.target (.name x)) none => some (k, x) | _ => none
  | _ => none

/-- All patterns that get the value of something, as in `const { useState: h } = React`. -/
partial def patternsVisit (_ : Unit) : Visit (StateM (List (List (String × String) × Expr))) where
  expr e := (patternsVisit ()).inExpr e
  stmt s := do
    if let .decl _ ds := s then for d in ds do if let .slot p (some e) := d then if let some xs := namesOf? p then modify ((xs, e) :: ·)
    (patternsVisit ()).inStmt s
  stmts ss := ss.mapM (patternsVisit ()).stmt
  target e := (patternsVisit ()).inTarget e

/-- The functions in objects, with their keys. -/
partial def tablesVisit (_ : Unit) : Visit (StateM (List (String × Func))) where
  expr e := do
    if let .object ps := e then for p in ps do match p with
      | .value k (.func f) | .method k .method f =>
        let k := match k with | .name x => some x | .computed e => keyText? e | .hidden _ => none
        if let some k := k then modify ((k, f) :: ·)
      | _ => pure ()
    (tablesVisit ()).inExpr e
  stmt s := (tablesVisit ()).inStmt s
  stmts ss := ss.mapM (tablesVisit ()).stmt
  target e := (tablesVisit ()).inTarget e

/-- Goes on until nothing new is found. `names` have one value each. -/
partial def Origins.more (names : List (String × Expr × Option (Func × List (String × String × Expr)))) (patterns : List (List (String × String) × Expr))
    (tables : List (String × Func × List (String × String × Expr))) (o : Origins) : Origins :=
  let n := names.foldl (init := o) fun n (x, e, inner) =>
    if n.its.contains x || n.gives.contains x then n else match n.find e with
    | some i => { n with its := n.its.insert x i }
    | none => match (match e with | .name y => n.gives[y]? | _ => inner.bind fun (f, sets) => n.moduleIn sets f) with
      | some m => { n with gives := n.gives.insert x m }
      | none => n
  let n := patterns.foldl (init := n) fun n (xs, e) => match n.find e with
    | some ⟨m, none⟩ => xs.foldl (fun n (k, x) => { n with its := n.its.insert x ⟨m, some k⟩ }) n
    | _ => n
  let n := tables.foldl (init := n) fun n (k, f, sets) => match n.moduleIn sets f with
    | some m => { n with table := n.table.insert k m }
    | none => n
  if n.its.size == o.its.size && n.gives.size == o.gives.size && n.table.size == o.table.size then n else Origins.more names patterns tables n

/-- What stands for something of React in a program in which each variable has a name of its own. -/
def Origins.of (ss : Script) : Origins :=
  let its : HashMap String OfReact := .ofList <| ss.flatMap fun
    | .importFrom names m _ => if !isReact m then [] else
      (names.default_.toList ++ names.all.toList).map (·, ⟨m, none⟩) ++ (names.some_.getD []).map fun (x, y) => (y, ⟨m, if x == "default" then none else some x⟩)
    | _ => []
  let values := (valuesIn ss).toList.filterMap fun (x, es) => match es with | [some e] => some (x, e) | _ => none
  let names := values.filter (!·.1.startsWith ".")
  let functions := values.filterMap fun (x, e) => match e with | .func f => some (x, f) | _ => none
  let patterns := ((ss.mapM (patternsVisit ()).stmt).run []).2
  let tables := ((ss.mapM (tablesVisit ()).stmt).run []).2
  let words := functions.map fun (x, f) => (x, f, wordsIn f)
  let helpers := (words.filter fun (_, f, ws) => ws.size < 40 && (ws.contains "__esModule" || ws.contains "default" && ws.contains "Module") && (setIn f).isEmpty).map (·.1)
  let requires := (words.filter fun (_, _, ws) => ws.size < 20 && ws.contains "exports").map (·.1) ++ tables.flatMap fun (_, f) => match f.params with
    | [_, _, .slot (.target (.name x)) none] => [x]
    | _ => []
  let names := names.map fun (x, e) => (x, e, (inner? e).map fun f => (f, setIn f))
  let tables := (tables.map fun (k, f) => (k, f, setIn f)).filter (!·.2.2.isEmpty)
  let version := (names.filterMap (·.2.2) ++ tables.map (·.2)).findSome? fun (f, sets) =>
    if moduleOfReact? f sets == some "react" then sets.findSome? fun | (_, "version", .str s) | (_, "version", .template [s] []) => some (Facts.Source.toText s) | _ => none else none
  Origins.more names patterns tables { its, requires := .ofList requires, helpers := .ofList helpers, version }

/-! ## The program without all of this -/

/-- Stands at the beginning of the statements among which React was. It's no name of the language. -/
def place : Stmt := .expr (.name "react-compiler/direct")

structure Uses where
  used : List OfReact := []
  /-- Whether `place` is there. -/
  isPlaced : Bool := false

/-- Writes `to i` for what stands for `i`, and leaves out what only brought React. `isPage` says that React is in the program itself. -/
partial def Origins.visit (o : Origins) (to : OfReact → String) (isPage : Bool) : Visit (StateM Uses) where
  expr e := match o.find e with
    | some i => .name <$> use i
    | none => match e with
      | .seq es => do match ← (es.filter fun e => (o.find e).isNone || some e == es.getLast?).mapM (o.visit to isPage).expr with
        | [e] => return e
        | es => return .seq es
      | .object ps => .object <$> (ps.filter fun
        | .value _ (.func f) | .method _ .method f => (o.moduleIn (setIn f) f).isNone
        | _ => true).mapM (o.visit to isPage).property
      | e => (o.visit to isPage).inExpr e
  stmt s := match s with
    | .exportDecl (.decl kind ds) => .exportDecl <$> (o.visit to isPage).inStmt (.decl kind ds)
    | .exportNames names none as => return .exportNames (← names.mapM fun (x, y) => return (← (o.its[x]?).elim (pure x) use, y)) none as
    | .for_ (some (.decl kind ds)) test step body => do
      let v := o.visit to isPage
      let ds ← v.slots (ds.filter (!isGone ·))
      return .for_ (if ds.isEmpty then none else some (.decl kind ds)) (← maybe v.expr test) (← maybe v.expr step) (← v.stmt body)
    | s => if (left s).isSome then (o.visit to isPage).inStmt ((left s).getD .empty) else return .empty
  stmts ss := do
    if isPage && !(← get).isPlaced && ss.any (fun s => bringsReact s) then
      modify ({ · with isPlaced := true })
      let (ds, ss) := ss.span (· matches .directive _)
      return ds ++ place :: prune ss (← (ss.filter fun s => (left s).isSome).mapM (o.visit to isPage).stmt)
    (ss.filter fun s => (left s).isSome).mapM (o.visit to isPage).stmt
  target
    | .name x => return .name x
    | e => (o.visit to isPage).inExpr e
where
  use (i : OfReact) : StateM Uses String := do
    modify fun u => if u.used.contains i then u else { u with used := u.used ++ [i] }
    return to i
  isGone : Slot → Bool
    | .slot (.target (.name x)) (some _) => o.its.contains x || o.gives.contains x
    | .slot p (some e) => (namesOf? p).isSome && (o.find e).any (·.name.isNone)
    | _ => false
  /-- What is left of a statement, if anything is. -/
  left : Stmt → Option Stmt
    | .decl kind ds => match ds.filter (!isGone ·) with
      | [] => none
      | ds => some (.decl kind ds)
    | .func f => if f.name.any o.gives.contains then none else some (.func f)
    | .expr (.seq es) => match es.filter fun e => !(o.find e).any (·.name.isNone) with
      | [] => none
      | [e] => some (.expr e)
      | es => some (.expr (.seq es))
    | .expr e => if (o.find e).any (·.name.isNone) then none else some (.expr e)
    | .importFrom names m as => if isReact m then none else some (.importFrom names m as)
    | s => some s
  bringsReact : Stmt → Bool
    | .func f => f.name.any o.gives.contains
    | .decl _ ds => ds.any fun
      | .slot (.target (.name x)) (some e) => o.gives.contains x || o.its.contains x || hasModule e
      | _ => false
    | _ => false
  hasModule : Expr → Bool
    | .object ps => ps.any fun
      | .value _ (.func f) | .method _ .method f => (o.moduleIn (setIn f) f).isSome
      | _ => false
    | _ => false

/-- What all of a module of React is called in `direct/index.js`. -/
def wholeOf (m : String) : String :=
  if m == "react" then "React" else if m == "react-dom" then "ReactDOM" else if m == "react-dom/client" then "ReactDOMClient" else if m == "react/compiler-runtime" then "ReactCompilerRuntime"
  else if isJsxModule m then "ReactJSX" else "Scheduler"

/-- What is left of a program without React. -/
structure Imported where
  /-- One import for each module of React that is used. -/
  imports : Script
  rest : Script
  /-- Whether React was in the program itself, and `place` is there. -/
  isPlaced : Bool
  /-- The modules of React that something else than a call is done with. They're gone, so the program can't run. -/
  missing : List String
  version : Option String

/-- The program without React. What it uses of React it has by imports, under names that nothing else has. -/
def imported (isPage : Bool) (ss : Script) : Imported :=
  let (own, names) := unique ss
  let o := Origins.of own
  let here := Code.namesIn own
  let to (i : OfReact) : String :=
    let x := i.name.getD (wholeOf i.module_)
    -- its own name is right when that isn't there for anything else
    ((x :: (List.range 1000).map fun n => s!"{x}_{n}").find? fun y => !names.count.contains y && (!here.contains y || o.its[y]? == some i)).getD x
  let (out, uses) := ((o.visit to isPage).stmts own).run {}
  let imports := (uses.used.map (·.module_)).eraseDups.map fun m =>
    let of := uses.used.filter (·.module_ == m)
    let some_ := of.filterMap fun i => i.name.map (·, to i)
    .importFrom { default_ := (of.find? (·.name.isNone)).map to, all := none, some_ := if some_.isEmpty then none else some some_ } m []
  let missing := (Code.namesIn out).toList.filterMap fun x => if o.gives.contains x then some ((names.original[x]?).getD x) else none
  { imports, rest := giveBack names out, isPlaced := uses.isPlaced, missing, version := o.version }

/-- The same for a module: everything that it has of React is there once, under a name that nothing else has. -/
def withOwnNames (ss : Script) : Script :=
  let { imports, rest, .. } := imported false ss
  let (ds, rest) := rest.span (· matches .directive _)
  ds ++ imports ++ rest

end ReactCompiler.Direct
