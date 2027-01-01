import ReactCompiler.Code.Lower

/-!
# Which functions are compiled

React Compiler looks at the functions at the top of a module (`Program.ts`): all of them, or only those that look like a component or a hook. Here each of them goes through `compile`, and comes
back as another function or as it is.
-/

namespace ReactCompiler.Code

open Facts.Syntax
open Std (HashMap HashSet)

/-- Which functions are compiled. -/
inductive Mode where
  /-- All functions at the top of the module. -/
  | all
  /-- Those that are named like a component or a hook, and call a hook or make JSX. -/
  | infer
deriving DecidableEq, Repr

/-- A function at the top of a module. -/
structure Top where
  func : Func
  isExpr : Bool
  /-- Its own name, or that of the variable that gets it. -/
  name : Option String
  /-- What is called with it: `memo`, `forwardRef`. -/
  callee : Option String := none

namespace Entry

/-- The names that are declared outside of all functions. It's a value of its own, so that it is made once for a module and not once for each question: with `let` in front of the `fun` of a
definition that gives a function, Lean would do that. -/
structure Outside where
  imports : HashMap String Global
  declared : HashSet String

def Outside.of (module_ : Script) : Outside where
  imports := .ofList <| module_.flatMap fun
    | .importFrom names source _ =>
      (names.default_.toList.map fun x => (x, .importDefault x source)) ++ (names.all.toList.map fun x => (x, .importNamespace x source)) ++
        ((names.some_.getD []).map fun (imported, x) => (x, .importSpecifier x source imported))
    | _ => []
  declared := .ofList <| module_.flatMap fun s =>
    let s := match s with | .exportDecl s | .exportDefault s => s | s => s
    (Scopes.lexical [s]).map (·.1) ++ Scopes.varNames s

/-- What such a name stands for. -/
def Outside.find (o : Outside) (x : String) : Global := match o.imports[x]? with
  | some g => g
  | none => if o.declared.contains x then .moduleLocal x else .global x

def isComponentName (x : String) : Bool := x.toList.head?.any fun c => 'A' ≤ c && c ≤ 'Z'

def isHookName (x : String) : Bool := x.startsWith "use" && (x.toList[3]?).any fun c => 'A' ≤ c && c ≤ 'Z' || '0' ≤ c && c ≤ '9'

/-- Whether an expression is a hook: `useX` or `React.useX`. A bundler writes `(0, react.useX)`. -/
def isHook : Expr → Bool
  | .name x => isHookName x
  | .member (.name m) false (.name x) => isHookName x && isComponentName m
  | .seq [.num _, .member (.name _) false (.name x)] => isHookName x
  | _ => false

/-- What the functions within it do doesn't count, but for the methods of its objects, as in React Compiler. -/
partial def ownVisit {α : Type} (f : Expr → List α) : Visit (StateM (Array α)) where
  expr e := do
    modify (· ++ (f e).toArray)
    match e with
    | .func _ | .class_ _ => return e
    | e => (ownVisit f).inExpr e
  stmt s := match s with
    | .func _ | .class_ _ => return s
    | s => (ownVisit f).inStmt s
  stmts ss := ss.mapM (ownVisit f).stmt
  target e := match e with
    | .name _ => return e
    | e => (ownVisit f).inExpr e

/-- What is found in the expressions of a function, but for those in functions within it. -/
def ownIn {α : Type} (f : Expr → List α) (g : Func) : List α := (((ownVisit f).func g).run #[]).2.toList

def usesHooksOrJsx (outside : String → Global) (f : Func) : Bool := !(ownIn (fun
  | .call g _ _ =>
    let isJsx := match g with
      | .name x => match outside x with | .importSpecifier _ m i => m.startsWith "react/jsx" && (i == "jsx" || i == "jsxs" || i == "jsxDEV") | _ => false
      | _ => false
    if isHook g || isJsx then [()] else []
  | _ => []) f).isEmpty

/-- Whether its parameters are those of a component: the props, and maybe a ref. -/
def hasComponentParams (f : Func) : Bool := match f.params, f.rest with
  | [], none | [_], none => true
  | [_, .slot (.target (.name x)) none], none => (x.splitOn "ref").length > 1 || (x.splitOn "Ref").length > 1
  | _, _ => false

/-- The values of its `return`s, in the order of the source. -/
partial def returnsOf (ss : List Stmt) : List (Option Expr) := ss.flatMap fun
  | .return_ e => [e]
  | .block ss => returnsOf ss
  | .if_ _ a b => returnsOf [a] ++ returnsOf b.toList
  | .for_ _ _ _ s | .forIn _ _ s | .forOf _ _ _ s | .while_ _ s | .doWhile s _ | .labelled _ s | .with_ _ s => returnsOf [s]
  | .switch _ cases => returnsOf (cases.flatMap (·.body))
  | .try_ body handler finalizer => returnsOf body ++ returnsOf (handler.elim [] (·.body)) ++ returnsOf (finalizer.getD [])
  | _ => []

/-- Whether the last of its `return`s has a value that React doesn't show, so that it is no component. -/
def returnsNoNode (f : Func) : Bool := match (returnsOf f.body).getLast? with
  | none => false
  | some none => true
  | some (some e) => match e with
    | .object _ | .func _ | .big _ | .class_ _ | .new .. => true
    | _ => false

/-- What a function is for React, by what it looks like. -/
def kind (outside : String → Global) (t : Top) : Option Graph.FunctionKind :=
  if !usesHooksOrJsx outside t.func then none
  else match t.name with
    | some x =>
      if isComponentName x then if hasComponentParams t.func && !returnsNoNode t.func then some .component else none
      else if isHookName x then some .hook else fromCallee
    | none => fromCallee
where
  /-- What is given to `memo` or `forwardRef` is a component, whatever its name. -/
  fromCallee := if t.isExpr && t.callee.any (["memo", "forwardRef"].contains ·) then some .component else none

def directives (f : Func) : List String := f.body.filterMap fun | .directive t => some (Facts.Source.toText t) | _ => none

/-- Whether the text of a directive is one of these, whatever its quotes. -/
def hasDirective (f : Func) (names : List String) : Bool := (directives f).any fun d => names.any fun n => d == n || d == s!"\"{n}\"" || d == s!"'{n}'"

def isWanted (mode : Mode) (outside : String → Global) (t : Top) : Bool :=
  if hasDirective t.func ["use no memo", "use no forget"] then false
  else if hasDirective t.func ["use memo", "use forget"] then true
  else match mode with
    | .all => true
    | .infer => (kind outside t).isSome

/-- The names of the functions that a function calls itself. -/
def callsOf (f : Func) : List String := ownIn (fun | .call (.name x) _ _ | .tagged (.name x) _ _ => [x] | _ => []) f

/-- Whether the value of an expression can be a hook, going by the names: `React.useId`, or `React.useId || (() => undefined)`. -/
partial def standsForHook (outside : String → Global) : Expr → Bool
  | .name x => isHookName x || match outside x with | .importSpecifier _ _ i => isHookName i | _ => false
  | .member _ _ (.name x) => isHookName x
  | .member _ _ (.computed (.str s)) => isHookName (Facts.Source.toText s).trimAscii.toString
  | .cond _ a b | .binary .or a b | .binary .and a b | .binary .coalesce a b => standsForHook outside a || standsForHook outside b
  | .seq es => es.getLast?.any (standsForHook outside)
  | .chain e => standsForHook outside e
  | _ => false

/-- All names that get such a value somewhere in a module, and aren't hooks by their own names: `state` in `const state = useState` and in `const { useState: state } = React`. -/
partial def aliasesVisit (outside : String → Global) : Visit (StateM (HashSet String)) where
  expr e := do
    if let .assign none p e := e then gets p (some e)
    (aliasesVisit outside).inExpr e
  stmt s := do
    if let .decl _ ds := s then for d in ds do if let .slot p e := d then gets p e
    (aliasesVisit outside).inStmt s
  stmts ss := ss.mapM (aliasesVisit outside).stmt
  target e := (aliasesVisit outside).inTarget e
where
  gets (p : Facts.Syntax.Pattern) (e : Option Expr) : StateM (HashSet String) Unit := do
    let names := match p with
      | .target (.name x) => if e.any (standsForHook outside) then [x] else []
      | .object ps _ => ps.flatMap fun (q : Facts.Syntax.PatternProperty) => match q with | .mk (.name k) p _ => if isHookName k then Scopes.boundIn p else [] | _ => []
      | _ => []
    for x in names do unless isHookName x do modify (·.insert x)

/-- The functions of a module that have hooks, and aren't hooks by their names, and the variables that stand for one. One that calls such a function is one of these, too. -/
def hiddenHooks (module_ : Script) (tops : List Top) : HashSet String :=
  let all := Outside.of module_
  let hasHook (f : Func) : Bool := !(ownIn (fun | .call g _ _ => if standsForHook all.find g then [()] else [] | _ => []) f).isEmpty
  let imported : HashSet String := .ofList <| all.imports.toList.filterMap fun (x, g) => match g with
    | .importSpecifier _ _ i => if isHookName i && !isHookName x then some x else none
    | _ => none
  let aliases := ((module_.mapM (aliasesVisit all.find).stmt).run imported).2
  -- what each of them calls, and who has hooks by itself
  let all := tops.filterMap fun t => t.name.bind fun x => if isHookName x then none else some (x, callsOf t.func, hasHook t.func)
  let rec go : Nat → HashSet String → HashSet String
    | 0, found => found
    | n + 1, found =>
      let more := all.filter fun (x, calls, _) => !found.contains x && calls.any found.contains
      if more.isEmpty then found else go n (more.foldl (fun found (x, _) => found.insert x) found)
  go all.length ((all.filter (·.2.2)).foldl (fun found (x, _) => found.insert x) aliases)

partial def callsVisit (_ : Unit) : Visit (StateM (Std.HashSet String)) where
  expr e := do
    match e with
    | .call (.name x) _ _ | .tagged (.name x) _ _ => modify (·.insert x)
    | _ => pure ()
    (callsVisit ()).inExpr e
  stmt s := (callsVisit ()).inStmt s
  stmts ss := ss.mapM (callsVisit ()).stmt
  target
    | .name x => return .name x
    | e => (callsVisit ()).inExpr e

/-- The names that are called like a function somewhere in a module. -/
def calledIn (script : Script) : Std.HashSet String := ((script.mapM (callsVisit ()).stmt).run {}).2

section
variable {m : Type → Type} [Monad m] (compile : Top → m Func) (around : List Stmt → m (List Stmt) → m (List Stmt))

mutual

/-- Each function at the top. Nothing within a function or a class is one. `around` gets the statements of each block, and what is done with them. -/
partial def visit (_ : Unit) : Visit m where
  expr e := expr e none none
  stmt s := stmt s
  stmts ss := around ss (ss.mapM stmt)
  target e := match e with
    | .name _ => return e
    | e => (visit ()).inExpr e

partial def expr (e : Expr) (name callee : Option String) : m Expr := match e with
  | .func f => .func <$> compile { func := f, isExpr := true, name := f.name.orElse fun _ => name, callee }
  | .class_ _ => return e
  | .call f opt args => do
    let x := match f with | .name x | .member (.name _) false (.name x) | .seq [_, .member (.name _) false (.name x)] => some x | _ => none
    return .call (← expr f none none) opt (← args.mapM fun
      | .expr e => .expr <$> expr e none x
      | .spread e => .spread <$> expr e none none
      | .hole => return .hole)
  | .assign none (.target (.name x)) e => .assign none (.target (.name x)) <$> expr e (some x) none
  | e => (visit ()).inExpr e

partial def stmt (s : Stmt) : m Stmt := match s with
  | .func f => .func <$> compile { func := f, isExpr := false, name := f.name }
  | .class_ _ => return s
  | .decl kind ds => .decl kind <$> ds.mapM fun
    | .slot (.target (.name x)) (some e) => return .slot (.target (.name x)) (some (← expr e (some x) none))
    | .slot p init => return .slot p (← maybe (expr · none none) init)
    | .hole => return .hole
  | s => (visit ()).inStmt s

end

end

end Entry

/-- A module with each function at the top as `compile` gives it back. -/
def eachTop {m : Type → Type} [Monad m] (compile : Top → m Func) (module_ : Script) : m Script := module_.mapM (Entry.stmt compile fun _ ss => ss)

/-- All of them. -/
def topsOf (module_ : Script) : List Top := ((eachTop (fun t => do modify (t :: ·); return t.func) module_ : StateM (List Top) Script).run []).2.reverse

end ReactCompiler.Code
