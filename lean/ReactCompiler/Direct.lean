import ReactCompiler.Code.Compile

/-!
# Without React

A module whose components need no React (spec 003). The JavaScript of a component stays, with the blocks that it remembers. Each piece of JSX becomes a template and its values:
`jsx("p", { title: a, children: ["Hi ", b] })` is `element(t, [a, b])`, where `t` is `["p", { title: 0 }, ["Hi ", 1]]`, once for the module. `direct/index.js` makes the elements of a template
once, and writes only the values that have changed.

`whyNot` says for which constructs that isn't done yet. It looks at the source, where a component still has its name. Nobody has to trust any of this: whether the page shows the same is decided by
the check of the whole page (spec 003 FR1).
-/

namespace ReactCompiler.Direct

open Facts.Syntax
open Code (Global topsOf compileModule readText Mode Verdict)

/-- Where the code for the page comes from. -/
def runtime : String := "react-compiler/direct"

/-! ## What is JSX -/

def isJsxModule (m : String) : Bool := m == "react/jsx-runtime" || m == "react/jsx-dev-runtime"

/-- A call that JSX became: what is made, its properties, and its key. -/
structure Jsx where
  tag : Expr
  props : Expr
  key : Option Expr

def jsx? (outside : String → Global) : Expr → Option Jsx
  | .call (.name f) false (.expr tag :: .expr props :: more) => match outside f with
    | .importSpecifier _ m "jsx" | .importSpecifier _ m "jsxs" | .importSpecifier _ m "jsxDEV" =>
      if !isJsxModule m then none else match more with
      | [] => some ⟨tag, props, none⟩
      | .expr (.unary .void _) :: _ => some ⟨tag, props, none⟩
      | .expr k :: _ => some ⟨tag, props, some k⟩
      | _ => none
    | _ => none
  | _ => none

/-- The properties of an element, when each has a name that is written out. -/
def named? : List Facts.Syntax.Property → Option (List (String × Expr))
  | [] => some []
  | .value (.name x) e :: ps => (named? ps).map ((x, e) :: ·)
  | .value (.computed (.str x)) e :: ps => (named? ps).map ((Facts.Source.toText x, e) :: ·)
  | _ => none

/-! ## What isn't done yet -/

/-- What `direct/index.js` has of React. -/
def has : List String :=
  ["useState", "useReducer", "useRef", "useMemo", "useCallback", "useEffect", "useLayoutEffect", "useInsertionEffect", "useContext", "createContext", "memo", "Fragment", "StrictMode"]

/-- The elements with which React DOM does nothing special. An `<input>` has a value that React keeps, a `<title>` goes to the head of the page, and an `<svg>` is made in another way. -/
def isPlainTag (t : String) : Bool :=
  ["a", "abbr", "address", "article", "aside", "b", "blockquote", "br", "button", "caption", "cite", "code", "dd", "del", "div", "dl", "dt", "em", "figcaption", "figure", "footer", "h1", "h2", "h3",
    "h4", "h5", "h6", "header", "hr", "i", "ins", "kbd", "li", "main", "mark", "nav", "ol", "p", "pre", "q", "s", "samp", "section", "small", "span", "strong", "sub", "sup", "table", "tbody", "td",
    "tfoot", "th", "thead", "time", "tr", "u", "ul", "var"].contains t

/-- What an attribute is called in the page, for those that are written as they are. Each of the others has a rule of its own in React DOM. -/
def attribute? (x : String) : Option String :=
  if x == "className" then some "class"
  else if ["id", "title", "role", "lang"].contains x || x.startsWith "data-" || x.startsWith "aria-" then some x
  else none

/-- The event of a listener, for those that go up from an element to the ones around it. -/
def event? (x : String) : Option String :=
  let x := if x.endsWith "Capture" then (x.dropEnd 7).toString else x
  if ["onClick", "onMouseDown", "onMouseUp", "onPointerDown", "onPointerUp", "onKeyDown", "onKeyUp"].contains x then some (x.drop 2).toString.toLower else none

def whyElement (t : String) (props : Expr) : List String := match props with
  | .object ps => match named? ps with
    | some ps => (if isPlainTag t then [] else [s!"<{t}>"]) ++ ps.filterMap fun (x, _) =>
      if x == "children" || x == "ref" || (attribute? x).isSome || (event? x).isSome then none else some s!"the attribute {x} of <{t}>"
    | none => [s!"<{t}> with properties that aren't written out"]
  | _ => [s!"<{t}> with properties that aren't written out"]

/-- Whether nothing is known of a property in what an element or a component gets, or it's there. -/
def mayHave (x : String) : Expr → Bool
  | .object ps => ((named? ps).map fun ps => ps.any (·.1 == x)).getD true
  | _ => true

/-- The module that a value comes from. -/
def moduleOf? (outside : String → Global) : Expr → Option String
  | .name x | .member (.name x) _ _ => match outside x with
    | .importDefault _ m | .importNamespace _ m | .importSpecifier _ m _ => some m
    | _ => none
  | _ => none

section
variable (outside : String → Global) (isComponent isContext : String → Bool)

def whyComponent (tag props : Expr) : List String := match tag with
  | .name c => match outside c with
    | .importSpecifier _ "react" "StrictMode" => []
    | .importSpecifier _ m "Fragment" =>
      if !isJsxModule m && m != "react" then [s!"<{c}>, which comes from {m}"]
      else if mayHave "ref" props then ["a fragment with a ref"] else []
    | .moduleLocal _ => if isComponent c || isContext c then [] else [s!"<{c}>, which is no function of this module"]
    | _ => [s!"<{c}>, which is no function of this module"]
  | .member (.name c) false (.name x) => if isContext c && (x == "Provider" || x == "Consumer") then [] else [s!"<{c}.{x}>, which is no context of this module"]
  | _ => ["an element whose type is computed"]

partial def whyVisit : Visit (StateM (List String)) where
  expr e := do
    let say (why : List String) : StateM (List String) Unit := modify (· ++ why)
    if let some j := jsx? outside e then
      match j.tag with
      | .str t => say (whyElement (Facts.Source.toText t) j.props)
      | tag => say (whyComponent outside isComponent isContext tag j.props)
      for x in j.props :: j.key.toList do discard (whyVisit.expr x)
      return e
    match e with
    | .name x => do
      match outside x with
      | .importSpecifier _ m y => if m == "react" && !has.contains y then say [y] else if isJsxModule m && y != "Fragment" then say [s!"{y}, which isn't called here"]
      | .importDefault _ "react" | .importNamespace _ "react" => say ["all of React as a value"]
      | _ => pure ()
      return e
    | .member (.name r) _ (.name x) => match outside r with
      | .importDefault _ "react" | .importNamespace _ "react" => say [s!"React.{x}"]; return e
      | _ => whyVisit.inExpr e
    | .call f _ args => do
      if let some m := moduleOf? outside f then
        if m != "react" && Code.Entry.isHook f then say [s!"a hook from {m}"]
        if let .name f := f then if outside f matches .importSpecifier _ "react" "useContext" then if let .expr c :: _ := args then if let some m := moduleOf? outside c then say [s!"a context from {m}"]
      whyVisit.inExpr e
    | e => whyVisit.inExpr e
  stmt s := whyVisit.inStmt s
  stmts ss := ss.mapM whyVisit.stmt
  target
    | .name x => return .name x
    | e => whyVisit.inExpr e

end

/-- The constants of a module with their values, and its functions. -/
def constants (module_ : Script) : List (String × Expr) := module_.flatMap fun s => match (match s with | .exportDecl s | .exportDefault s => s | s => s) with
  | .decl .const ds => ds.filterMap fun
    | .slot (.target (.name x)) (some e) => some (x, e)
    | _ => none
  | .func f => f.name.toList.map (·, .func f)
  | _ => []

/-- What a call of a function of React gets. -/
def calls? (outside : String → Global) (name : String) : Expr → Option (List Item)
  | .call (.name f) _ args => if (match outside f with | .importSpecifier _ "react" x => x == name | _ => false) then some args else none
  | _ => none

/-- The variables of a module with a context. -/
def contextsOf (module_ : Script) : List String :=
  (constants module_).filterMap fun (x, e) => (calls? (Code.Entry.outside module_) "createContext" e).map fun _ => x

/-- Those with a component: a function, or what `memo` gives for one. -/
def componentsOf (module_ : Script) : List String :=
  let all := constants module_
  let functions := all.filterMap fun (x, e) => if e matches .func _ then some x else none
  functions ++ all.filterMap fun (x, e) => match calls? (Code.Entry.outside module_) "memo" e with
    | some (.expr (.func _) :: _) => some x
    | some (.expr (.name f) :: _) => if functions.contains f then some x else none
    | _ => none

def isReact (m : String) : Bool := m == "react" || m == "react-dom/client" || m == "react/compiler-runtime" || isJsxModule m

/-- What a module uses that isn't done yet, with the function in which it is. -/
def whyNot (module_ : Script) : List (String × String) :=
  let outside := Code.Entry.outside module_
  let names := componentsOf module_
  let others := module_.flatMap fun
    | .importFrom names m _ =>
      if m == "react-dom/client" then ((names.some_.getD []).map (·.1)).filter (· != "createRoot") ++ names.default_.toList ++ names.all.toList
      else if m.startsWith "react-dom" then [m] else []
    | .exportNames _ (some m) _ | .exportAll _ m _ => if isReact m || m.startsWith "react-dom" then [s!"what it exports of {m}"] else []
    | _ => []
  others.map ("the module", ·) ++ module_.flatMap fun s =>
    let owner := ((topsOf [s]).head?.bind (·.name)).getD "the module"
    ((((whyVisit outside names.contains (contextsOf module_).contains).stmt s).run []).2.eraseDups).map (owner, ·)

/-! ## Templates -/

structure State where
  /-- All templates so far. -/
  templates : List Expr := []
  /-- Whether a component gets `{...properties}`. -/
  spreads : Bool := false

/-- The listeners in a template, without those for the way down. -/
partial def listenersIn : Expr → List String
  | .array [_, .expr (.object ps), .expr (.array cs)] =>
    let own := ((named? ps).getD []).filterMap fun (x, v) => if v matches .num _ && (event? x).isSome then some (if x.endsWith "Capture" then (x.dropEnd 7).toString else x) else none
    own ++ cs.flatMap fun | .expr e => listenersIn e | _ => []
  | _ => []

/-- The children that are written out, when there are several. With `...` among them nobody knows how many there are, and they're one value. So is an array with one child: for React that isn't the
same as the child alone. -/
def childrenOf : Expr → List Expr
  | .array items => if items.length < 2 then [.array items] else (items.mapM fun | Item.expr e => some e | _ => none).getD [.array items]
  | e => [e]

/-- A property of a template. It has a plain name when it can. -/
def property (x : String) (e : Expr) : Facts.Syntax.Property :=
  .value (if x.toList.all fun c => c.isAlphanum then .name x else .computed (.text x)) e

/-- What a template has in the place of something, and the values that it gets so far. -/
partial def part (outside : String → Global) (e : Expr) : StateM (List Expr) Expr := do
  let value : StateM (List Expr) Expr := modifyGet fun vs => (.num vs.length.toFloat, vs ++ [e])
  match e with
  | .str s => if s.length == 0 then value else return e
  | e => match jsx? outside e with
    | some ⟨.str tag, .object ps, none⟩ =>
      let some ps := named? ps | value
      let mut attributes : List Facts.Syntax.Property := []
      let mut children : List Item := []
      for (x, v) in ps do
        if x == "children" then children := (← (childrenOf v).mapM (part outside)).map Item.expr
        else
          let hole ← match v with
            | .str _ => pure v
            | v => modifyGet fun vs => (Expr.num vs.length.toFloat, vs ++ [v])
          attributes := attributes ++ [property ((attribute? x).getD x) hole]
      return .array [.expr (.str tag), .expr (.object attributes), .expr (.array children)]
    | _ => value

/-- The same call without its key. -/
def withoutKey : Expr → Expr
  | .call f o (tag :: props :: _) => .call f o [tag, props]
  | e => e

/-- `name` is that of a template, by its number. -/
partial def visit (outside : String → Global) (element : String) (name : Nat → String) : Visit (StateM State) where
  expr e := match jsx? outside e with
    | some ⟨.str _, _, key⟩ => do
      -- the key belongs to the piece as a whole
      let (t, values) := (part outside (withoutKey e)).run []
      if !(t matches .array _) then return ← (visit outside element name).inExpr e
      let values ← values.mapM (visit outside element name).expr
      let key ← key.mapM (visit outside element name).expr
      let n ← modifyGet fun s => match s.templates.findIdx? (· == t) with
        | some n => (n, s)
        | none => (s.templates.length, { s with templates := s.templates ++ [t] })
      return .call (.name element) false (.expr (.name (name n)) :: .expr (.array (values.map .expr)) :: key.toList.map .expr)
    | some ⟨tag, props, key⟩ => do
      let all ← (tag :: props :: key.toList).mapM (visit outside element name).expr
      -- React looks for a key among the properties, too. Babel writes `{...{ key }}` as `{ key }`
      let hasKey := mayHave "key" props
      if hasKey then modify fun s => { s with spreads := true }
      return .call (.name (if hasKey then element ++ "Spread" else element)) false (all.map .expr)
    | none => (visit outside element name).inExpr e
  stmt s := (visit outside element name).inStmt s
  stmts ss := ss.mapM (visit outside element name).stmt
  target
    | .name x => return .name x
    | e => (visit outside element name).inExpr e

/-- The module with templates for its JSX. What it has of React comes from `runtime`. -/
def convert (module_ : Script) : Script :=
  let outside := Code.Entry.outside module_
  let taken := Code.namesIn module_
  let fresh (x : String) : String := ((x :: (List.range 1000).map fun i => s!"{x}{i}").find? (!taken.contains ·)).getD x
  let element := fresh "_element"
  let prefix_ := fresh "_t"
  let name (n : Nat) : String := fresh s!"{prefix_}{n}_"
  let (out, s) := (module_.mapM (visit outside element name).stmt).run {}
  let out := out.filterMap fun
    | .importFrom names m as => if !isReact m then some (.importFrom names m as) else
      match (names.some_.getD []).filter fun (x, _) => !["jsx", "jsxs", "jsxDEV"].contains x with
      | [] => none
      | xs => some (.importFrom { default_ := none, all := none, some_ := some xs } runtime [])
    | s => some s
  let (ds, ss) := out.span (· matches .directive _)
  let events := fresh "_events"
  let listeners := (s.templates.flatMap listenersIn).eraseDups.filterMap fun x => (event? x).map fun e => Stmt.expr (.assign none (.target (.member (.name events) false (.name e))) (.text x))
  let names := ("element", element) :: (if s.spreads then [("spread", element ++ "Spread")] else []) ++ if listeners.isEmpty then [] else [("events", events)]
  let templates := s.templates.zipIdx.map fun (t, n) => .decl .const [.slot (.target (.name (name n))) (some t)]
  ds ++ .importFrom { default_ := none, all := none, some_ := some names } runtime [] :: templates ++ listeners ++ ss

/-- What came of a module. -/
inductive Outcome where
  | direct (text : String)
  /-- It needs React, for these constructs, each with the function that it is in. -/
  | react (why : List (String × String))

/-- A module as text, and what it becomes: first its blocks, and then its templates. -/
def compileText (mode : Mode) (source : String) : Except String (Outcome × List (String × Verdict)) := do
  let (isModule, script) ← readText (Facts.Source.ofString source)
  let o := compileModule mode isModule script
  let why := whyNot script
  if !why.isEmpty then return (.react why, o.said)
  let out := convert o.out
  let text := Facts.Syntax.print out
  unless (readText text).toOption == some (isModule, out) do throw "the module that comes out can't be read again"
  return (.direct (Facts.Source.toText text), o.said)

end ReactCompiler.Direct
