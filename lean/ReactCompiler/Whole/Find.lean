import Facts.Syntax.Print
import Facts.Syntax.Read
import ReactCompiler.Choose.Shapes
import ReactCompiler.Code.Entry

/-!
# The components in a page

A page is one script with all that it needs, React included, as a bundler makes it. No `import` says there what a name stands for, and a minifier has given most things another name. What stays are
the names of properties: `(0, n.useState)(0)` calls React's `useState`, and so does `h(0)` after `var { useState: h } = React`. A component is what `jsx` gets as its type, and a function that
calls hooks and is called itself is one. A wrong guess costs a block and is never a wrong page, since the check looks at the whole page (`ReactCompiler/Whole/Compile.lean`).
-/

namespace ReactCompiler.Whole

open Ecma
open Facts.Syntax
open Std (HashMap HashSet)
open Code

/-! ## What the names stand for -/

/-- The module that exports this, when it's something of React that the compiler knows. -/
def moduleOf (x : String) : Option String :=
  if ["jsx", "jsxs", "jsxDEV", "Fragment"].contains x then some "react/jsx-runtime" else if Choose.Shapes.hooks.any (·.1 == x) then some "react" else none

/-- What is done with names anywhere in some statements. -/
structure Uses where
  /-- JSX gets it as a type. -/
  tags : HashSet String := {}
  called : HashSet String := {}
  /-- Somebody reads a hook of React from it. -/
  owners : HashSet String := {}
deriving Inhabited

/-- Some statements that declare names for themselves. -/
structure Scope where
  names : HashMap String Global := {}
  uses : Thunk Uses := .pure {}

def find? (scopes : List Scope) (x : String) : Option Global := scopes.findSome? (·.names[x]?)

/-- The object and the property that an expression reads, as `o.x` or `(0, o.x)`. -/
def read? : Expr → Option (String × String)
  | .member (.name o) false (.name x) | .seq [.num _, .member (.name o) false (.name x)] => some (o, x)
  | _ => none

/-- The names that a function declares for itself. -/
def ownNames (f : Func) : List String := Scopes.boundInAll f.params ++ f.rest.elim [] Scopes.boundIn ++ (Scopes.lexical f.body).map (·.1) ++ f.body.flatMap Scopes.varNames

section
variable (scopes : List Scope)

/-- The name that something of React has there, or a hook of the page. -/
def original? : Expr → Option String
  | .name x => match find? scopes x with
    | some (.importSpecifier _ _ i) => some i
    | _ => if Entry.isHookName x then some x else none
  | e => (read? e).map (·.2)

partial def usesVisit : Visit (StateM Uses) where
  expr e := do
    if let some (o, x) := read? e then if moduleOf x == some "react" then modify fun u => { u with owners := u.owners.insert o }
    if let .call f _ args := e then
      if let .name x := f then modify fun u => { u with called := u.called.insert x }
      if (original? scopes f).any ["jsx", "jsxs", "jsxDEV", "createElement"].contains then
        if let .expr (.name t) :: _ := args then modify fun u => { u with tags := u.tags.insert t }
    usesVisit.inExpr e
  stmt s := do
    if let .decl _ ds := s then for d in ds do
      if let .slot (.object ps _) (some (.name o)) := d then
        if ps.any fun | .mk (.name k) _ _ => moduleOf k == some "react" | _ => false then modify fun u => { u with owners := u.owners.insert o }
    usesVisit.inStmt s
  stmts ss := ss.mapM usesVisit.stmt
  target e := usesVisit.inTarget e

def callsHooks (f : Func) : Bool :=
  let own := ownNames f
  !(Entry.ownIn (fun
    | .call g _ _ =>
      let isOwn := match g, read? g with | .name x, _ | _, some (x, _) => own.contains x | _, _ => false
      if !isOwn && (original? scopes g).any Entry.isHookName then [()] else []
    | _ => []) f).isEmpty

end

/-- The functions that some statements declare. -/
def functionsOf (ss : List Stmt) : List (String × Func) := ss.flatMap fun
  | .func f => f.name.toList.map (·, f)
  | .decl _ ds => ds.filterMap fun | .slot (.target (.name x)) (some (.func f)) => some (x, f) | _ => none
  | _ => []

/-- The names that some statements declare among others. A function that calls hooks, is called itself and is no component gets the name of a hook. -/
partial def scopeOf (outer : List Scope) (ss : List Stmt) : Scope :=
  let all : HashMap String Global := .ofList (((Scopes.lexical ss).map (·.1) ++ ss.flatMap Scopes.varNames).map fun x => (x, .moduleLocal x))
  let patterns := ss.flatMap fun | .decl _ ds => ds.filterMap (fun | .slot (.object ps _) _ => some ps | _ => none) | _ => []
  let names := patterns.flatten.foldl (init := all) fun all => fun
    | .mk (.name k) (.target (.name x)) none => match moduleOf k with
      | some m => all.insert x (.importSpecifier x m k)
      | none => all
    | _ => all
  let uses : Thunk Uses := ⟨fun _ => ((ss.mapM (usesVisit ({ names } :: outer)).stmt).run {}).2⟩
  let rec marked (names : HashMap String Global) (fs : List (String × Func)) : HashMap String Global :=
    let (hooks, others) := fs.partition fun (x, f) => callsHooks ({ names } :: outer) f && !uses.get.tags.contains x && uses.get.called.contains x
    if hooks.isEmpty then names else marked (hooks.foldl (fun names (x, _) => names.insert x (.importSpecifier x "this page" s!"use0{x}")) names) others
  { names := marked names ((functionsOf ss).filter fun (x, _) => !Entry.isHookName x), uses }

/-! ## A function that can be compiled by itself -/

/-- Names for what a function reads from outside, each with the expression that it stands for. -/
abbrev Aliases := HashMap String (Expr × Global)

/-- Gives `(0, o.x)`, `o.useState` and a name that stands for something of React the name that it has there. `isOutside` says of a name whether it isn't a variable of the function. -/
partial def aliasVisit (scopes : List Scope) (isOutside : String → Bool) (taken : HashSet String) : Visit (StateM Aliases) where
  expr e := do
    let inside := (aliasVisit scopes isOutside taken).inExpr e
    match e with
    | .name x => if !isOutside x then return e else match find? scopes x with
      | some (.importSpecifier _ m i) => if i == x then return e else named e m i
      | _ => return e
    | e => match read? e with
      | some (o, x) => if isOutside o && (e matches .seq _ || (moduleOf x).isSome) then named e ((moduleOf x).getD o) x else inside
      | none => inside
  stmt s := (aliasVisit scopes isOutside taken).inStmt s
  stmts ss := ss.mapM (aliasVisit scopes isOutside taken).stmt
  target e := (aliasVisit scopes isOutside taken).inTarget e
where
  named (e : Expr) (module x : String) : StateM Aliases Expr := do
    let all ← get
    if let some (y, _) := all.toList.find? fun (_, e', _) => e' == e then return .name y
    let y := ((x :: (List.range 1000).map fun i => s!"{x}_{i}").find? fun y => !taken.contains y && !all.contains y).getD x
    modify (·.insert y (e, .importSpecifier y module x))
    return .name y

/-- Where a function is: what the names stand for, from the inside to the outside, and whether the code is strict. -/
structure Around where
  scopes : List Scope := []
  strict : Bool := false

/-- A component or a hook in a page. -/
structure Found where
  name : String
  /-- As it is in the page. -/
  source : Func
  /-- With a name for all that it reads from other objects, and one for itself that says what it is. -/
  top : Top
  aliases : Aliases
  around : Around
  /-- How it can ask React for a cache with so many places, and the names that this needs from outside. -/
  cache : Nat → Expr
  needs : List String

def Found.outside (f : Found) (x : String) : Global := match f.aliases[x]?, find? f.around.scopes x with
  | some (_, g), _ | none, some g => g
  | none, none => .global x

/-- The script of a page, and what is the same for all of it. -/
structure Bundle where
  script : Script
  /-- All names in it. -/
  taken : HashSet String
  /-- Whether its React has caches for the compiler. Otherwise a cache is a state. -/
  hasCaches : Bool

partial def cachesVisit (_ : Unit) : Visit (StateM Bool) where
  expr e := do
    if let .member _ _ (.name "__COMPILER_RUNTIME") := e then set true
    (cachesVisit ()).inExpr e
  stmt s := (cachesVisit ()).inStmt s
  stmts ss := ss.mapM (cachesVisit ()).stmt
  target e := do
    if let .member _ _ (.name "__COMPILER_RUNTIME") := e then set true
    (cachesVisit ()).inTarget e

def Bundle.of (script : Script) : Bundle :=
  { script, taken := ((script.mapM (Scopes.namesVisit ()).stmt).run {}).2, hasCaches := ((script.mapM (cachesVisit ()).stmt).run false).2 }

/-- A name that isn't in the page. -/
def Bundle.fresh (p : Bundle) (x : String) : String := ((x :: (List.range 1000).map fun i => s!"{x}{i}").find? (!p.taken.contains ·)).getD x

def call (f : Expr) (args : List Expr) : Expr := .call f false (args.map .expr)

def arrow (params : List String) (e : Expr) : Expr :=
  .func { name := none, arrow := true, async := false, generator := false, params := params.map fun x => .slot (.target (.name x)) none, rest := none, body := [.return_ (some e)] }

/-- How to ask for a cache where these names are declared, and the names that this needs. At first all places of a cache have the same in them, and nobody else has that: in a state it's the
cache itself. -/
def Bundle.cache? (p : Bundle) (scopes : List Scope) : Option ((Nat → Expr) × List String) :=
  let get (o x : String) : Expr := .member (.name o) false (.name x)
  -- The innermost scope in which it's declared is the one that counts.
  let owner := scopes.zipIdx.findSome? fun (s, i) => s.uses.get.owners.toList.find? fun o => s.names.contains o && !(scopes.take i).any (·.names.contains o)
  let isState : Global → Bool := fun | .importSpecifier _ "react" "useState" => true | _ => false
  let state := (owner.map fun o => (get o "useState", o)) <|> (scopes.findSome? fun s => s.names.toList.find? (isState ·.2)).map fun (x, _) => (.name x, x)
  match p.hasCaches, owner with
  | true, some o => some (fun n => call (.member (get o "__COMPILER_RUNTIME") false (.name "c")) [.num (Float.ofNat n)], [o])
  | _, _ => state.map fun (state, x) => (fun n =>
    let empty := call (arrow ["$"] (call (get "$" "fill") [.name "$"])) [call (.name "Array") [.num (Float.ofNat n)]]
    .member (call state [arrow [] empty]) false (.computed (.num 0)), [x, "Array"])

/-- The function as one that can be compiled, when it is a component or a hook. One that is called, and that has no hooks, is neither: it would ask for a cache wherever somebody calls it. -/
def Bundle.found? (p : Bundle) (around : Around) (t : Top) : Option Found := do
  let uses := (around.scopes.head?.map (·.uses.get)).getD {}
  let name := t.name.getD "a function without a name"
  let isTag := uses.tags.contains name || t.callee.any ["memo", "forwardRef"].contains
  guard (t.name.isSome || isTag)
  let isCalled := uses.called.contains name
  let isHook := Entry.isHookName name || !isTag && callsHooks around.scopes t.func && !(Entry.isComponentName name && !isCalled)
  guard (isHook || (isTag || Entry.isComponentName name) && !isCalled)
  let own : HashSet String := .ofList ((resolve t.func t.isExpr).2.toList.map (·.2.original))
  let (func, aliases) := ((aliasVisit around.scopes (!own.contains ·) p.taken).func t.func).run {}
  let (cache, needs) ← p.cache? around.scopes
  let says := if isHook then if Entry.isHookName name then name else s!"use0{name}" else if Entry.isComponentName name then name else s!"Component_{name}"
  let f : Found := { name, source := t.func, top := { t with func, name := some says }, aliases, around, cache, needs }
  guard (Entry.isWanted .infer f.outside f.top)
  return f

/-- Whether some statements read or write React's internals, outside of the functions in them. -/
partial def internalsVisit (_ : Unit) : Visit (StateM Bool) where
  expr e := do
    match e with
    | .func _ | .class_ _ => return e
    | .object ps => return .object (← ps.mapM fun | .method k kind f => return .method k kind f | p => (internalsVisit ()).property p)
    | .member _ _ (.name x) => if isInternal x then set true
    | _ => pure ()
    (internalsVisit ()).inExpr e
  stmt s := match s with | .func _ | .class_ _ => return s | s => (internalsVisit ()).inStmt s
  stmts ss := ss.mapM (internalsVisit ()).stmt
  target e := do
    if let .member _ _ (.name x) := e then if isInternal x then set true
    (internalsVisit ()).inTarget e
where
  isInternal (x : String) : Bool := x == "__CLIENT_INTERNALS_DO_NOT_USE_OR_WARN_USERS_THEY_CANNOT_UPGRADE"

/-- Goes on with some statements that declare names for themselves. In the modules of React itself there is nothing to compile. -/
def within {m : Type → Type} [Monad m] (ss : List Stmt) (x : ReaderT Around m (List Stmt)) : ReaderT Around m (List Stmt) := fun a =>
  if ((ss.mapM (internalsVisit ()).stmt).run false).2 then return ss
  else x { scopes := scopeOf a.scopes ss :: a.scopes, strict := a.strict || Lower.hasUseStrict ss }

/-- Goes through the functions that are no component, too: a bundle has its modules in functions. -/
partial def Bundle.look (p : Bundle) (t : Top) : ReaderT Around (StateM (Array Found)) Func := fun a => match p.found? a t with
  | some f => do modify (·.push f); return t.func
  | none =>
    let own := t.func.name.toList ++ Scopes.boundInAll t.func.params ++ t.func.rest.elim [] Scopes.boundIn
    (Entry.visit p.look within ()).func t.func { a with scopes := { names := .ofList (own.map fun x => (x, .moduleLocal x)) } :: a.scopes }

/-- The components and hooks of a page, in the order of its text. -/
def Bundle.found (p : Bundle) : List Found := ((within p.script (p.script.mapM (Entry.stmt p.look within)) {}).run #[]).2.toList

/-! ## Where they are in the text -/

/-- A function in the text of a page. -/
structure Place where
  start : Nat
  stop : Nat
  /-- Where the innermost function around it ends, or the script: a declaration can come there. -/
  inside : Nat
  func : Func
  isDeclaration : Bool

/-- All functions of a tree that could be components. Of two readings of the same text the one that counts is the one that is covered. -/
partial def placesIn (src : Array Nat) (n : ParseNode) (inside : Nat := src.size) (found : Array Place := #[]) : Array Place :=
  match n with
  | .node _ alt _ _ start stop kids covers =>
    let inside := if ParseNode.lhs 8 alt == n%"FunctionBody" then stop else inside
    let here : Option (Func × Bool) := match alt with
      | n%"FunctionDeclaration.1" | n%"FunctionDeclaration.2" => (Read.function src n).toOption.map (·, true)
      | n%"FunctionExpression.1" | n%"ArrowFunction.1" => match Read.expr src n with
        | .ok (.func f) => some (f, false)
        | _ => none
      | _ => none
    let found := match here with
      | some (func, isDeclaration) => found.push { start, stop, inside, func, isDeclaration }
      | none => found
    (if covers.isEmpty then kids else covers).foldl (fun found k => placesIn src k inside found) found
  | _ => found

/-- Each of the functions at its place. The two lists are in the same order, and a function that isn't found is left out. -/
def located : List Found → List Place → List (Found × Place)
  | f :: fs, ps => match ps.dropWhile fun p => !(p.func == f.source) with
    | p :: ps => (f, p) :: located fs ps
    | [] => located fs ps
  | [], _ => []

end ReactCompiler.Whole
