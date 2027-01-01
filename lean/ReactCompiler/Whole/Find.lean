import Facts.Syntax.Print
import Facts.Syntax.Read
import ReactCompiler.Choose.Shapes
import ReactCompiler.Code.Entry

/-!
# The components in a page

A page is one script with all that it needs, React included, as a bundler makes it. No `import` says there what a name stands for, so this goes by the names of properties:
`(0, import_react.useState)(0)` calls React's `useState`, and so does `useState(0)` after `var { useState } = React`. A wrong guess costs a block and is never a wrong page, since the check looks
at the whole page (`ReactCompiler/Whole/Compile.lean`).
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

/-- What the names stand for that some statements declare. -/
abbrev Scope := HashMap String Global

def scopeOf (ss : List Stmt) : Scope :=
  let all : Scope := .ofList (((Scopes.lexical ss).map (·.1) ++ ss.flatMap Scopes.varNames).map fun x => (x, .moduleLocal x))
  let patterns := ss.flatMap fun | .decl _ ds => ds.filterMap (fun | .slot (.object ps _) _ => some ps | _ => none) | _ => []
  patterns.flatten.foldl (init := all) fun all => fun
    | .mk (.name k) (.target (.name x)) none => match moduleOf k with
      | some m => all.insert x (.importSpecifier x m k)
      | none => all
    | _ => all

def find? (scopes : List Scope) (x : String) : Option Global := scopes.findSome? (·[x]?)

/-- Each name of a property that is read or written by its name, with the name of the object when that is a variable. -/
partial def membersVisit {σ : Type} (f : Option String → String → StateM σ Unit) : Visit (StateM σ) where
  expr e := do
    if let .member o _ (.name x) := e then f (match o with | .name o => some o | _ => none) x
    (membersVisit f).inExpr e
  stmt s := do
    if let .decl _ ds := s then for d in ds do
      if let .slot (.object ps _) (some (.name o)) := d then for p in ps do
        if let .mk (.name k) _ _ := p then f (some o) k
    (membersVisit f).inStmt s
  stmts ss := ss.mapM (membersVisit f).stmt
  target e := do
    if let .member o _ (.name x) := e then f (match o with | .name o => some o | _ => none) x
    (membersVisit f).inTarget e

/-! ## A function that can be compiled by itself -/

/-- Names for what a function reads from other objects, each with the expression that it stands for. -/
abbrev Aliases := HashMap String (Expr × Global)

/-- Gives `(0, o.x)` and `o.useState` a name, when `o` isn't a variable of the function. -/
partial def aliasVisit (isOutside : String → Bool) (taken : HashSet String) : Visit (StateM Aliases) where
  expr e := match e with
    | .seq [.num _, .member (.name o) false (.name x)] => if isOutside o then named e o x else (aliasVisit isOutside taken).inExpr e
    | .member (.name o) false (.name x) => if isOutside o && (moduleOf x).isSome then named e o x else (aliasVisit isOutside taken).inExpr e
    | e => (aliasVisit isOutside taken).inExpr e
  stmt s := (aliasVisit isOutside taken).inStmt s
  stmts ss := ss.mapM (aliasVisit isOutside taken).stmt
  target e := (aliasVisit isOutside taken).inTarget e
where
  named (e : Expr) (o x : String) : StateM Aliases Expr := do
    let all ← get
    if let some (y, _) := all.toList.find? fun (_, e', _) => e' == e then return .name y
    let y := ((x :: (List.range 1000).map fun i => s!"{x}_{i}").find? fun y => !taken.contains y && !all.contains y).getD x
    modify (·.insert y (e, .importSpecifier y ((moduleOf x).getD o) x))
    return .name y

/-- Where a function is: what the names stand for, from the inside to the outside, whether the code is strict, and the statements that it's among. -/
structure Around where
  scopes : List Scope := []
  strict : Bool := false
  beside : List Stmt := []

/-- A component or a hook in a page. -/
structure Found where
  /-- As it is in the page. -/
  source : Func
  /-- With a name for all that it reads from other objects. -/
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
  /-- The names of the objects that somebody reads React's hooks from. -/
  owners : List String
  /-- Whether its React has caches for the compiler. Otherwise a cache is a state. -/
  hasCaches : Bool

def Bundle.of (script : Script) : Bundle :=
  let members : StateM (HashSet String × Bool) Script := script.mapM (membersVisit fun o x => do
    if let some o := o then if moduleOf x == some "react" then modify fun (os, b) => (os.insert o, b)
    if x == "__COMPILER_RUNTIME" then modify fun (os, _) => (os, true)).stmt
  let (_, owners, hasCaches) := members.run ({}, false)
  { script, taken := ((script.mapM (Scopes.namesVisit ()).stmt).run {}).2, owners := owners.toList, hasCaches }

/-- A name that isn't in the page. -/
def Bundle.fresh (p : Bundle) (x : String) : String := ((x :: (List.range 1000).map fun i => s!"{x}{i}").find? (!p.taken.contains ·)).getD x

def call (f : Expr) (args : List Expr) : Expr := .call f false (args.map .expr)

def arrow (params : List String) (e : Expr) : Expr :=
  .func { name := none, arrow := true, async := false, generator := false, params := params.map fun x => .slot (.target (.name x)) none, rest := none, body := [.return_ (some e)] }

/-- How to ask for a cache where these names are declared, and the names that this needs. At first all places of a cache have the same in them, and nobody else has that: in a state it's the
cache itself. -/
def Bundle.cache? (p : Bundle) (scopes : List Scope) : Option ((Nat → Expr) × List String) :=
  let get (o x : String) : Expr := .member (.name o) false (.name x)
  let owner := p.owners.find? fun o => (find? scopes o).isSome
  let isState : Global → Bool := fun | .importSpecifier _ "react" "useState" => true | _ => false
  let state := (owner.map fun o => (get o "useState", o)) <|> (scopes.findSome? fun s => s.toList.find? (isState ·.2)).map fun (x, _) => (.name x, x)
  match p.hasCaches, owner with
  | true, some o => some (fun n => call (.member (get o "__COMPILER_RUNTIME") false (.name "c")) [.num (Float.ofNat n)], [o])
  | _, _ => state.map fun (state, x) => (fun n =>
    let empty := call (arrow ["$"] (call (get "$" "fill") [.name "$"])) [call (.name "Array") [.num (Float.ofNat n)]]
    .member (call state [arrow [] empty]) false (.computed (.num 0)), [x, "Array"])

/-- The function as one that can be compiled, when it is a component or a hook. -/
def Bundle.found? (p : Bundle) (around : Around) (t : Top) : Option Found := do
  guard (t.name.any (fun x => Entry.isComponentName x || Entry.isHookName x) || t.callee.any ["memo", "forwardRef"].contains)
  let own : HashSet String := .ofList ((resolve t.func t.isExpr).2.toList.map (·.2.original))
  let (func, aliases) := ((aliasVisit (!own.contains ·) p.taken).func t.func).run {}
  let (cache, needs) ← p.cache? around.scopes
  let f : Found := { source := t.func, top := { t with func }, aliases, around, cache, needs }
  guard (Entry.isWanted .infer f.outside f.top)
  return f

/-- Goes on with some statements that declare names for themselves. -/
def within {m : Type → Type} (ss : List Stmt) (x : ReaderT Around m (List Stmt)) : ReaderT Around m (List Stmt) := fun a =>
  x { scopes := scopeOf ss :: a.scopes, strict := a.strict || Lower.hasUseStrict ss, beside := ss }

/-- Goes through the functions that are no component, too: a bundle has its modules in functions. -/
partial def Bundle.look (p : Bundle) (t : Top) : ReaderT Around (StateM (Array Found)) Func := fun a => match p.found? a t with
  | some f => do modify (·.push f); return t.func
  | none =>
    let own := t.func.name.toList ++ Scopes.boundInAll t.func.params ++ t.func.rest.elim [] Scopes.boundIn
    (Entry.visit p.look within ()).func t.func { a with scopes := .ofList (own.map fun x => (x, .moduleLocal x)) :: a.scopes }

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

/-- All functions of a tree that could be components. Of two readings of the same text the one that counts is the one that is covered. A function with a parameter `exports` is a module that was
written for CommonJS, and nothing in it is looked at: React itself is made of these. -/
partial def placesIn (src : Array Nat) (n : ParseNode) (inside : Nat := src.size) (found : Array Place := #[]) : Array Place :=
  match n with
  | .node _ alt _ _ start stop kids covers =>
    if kids.any fun k => k.nonterminal == n%"FormalParameters" || k.nonterminal == n%"UniqueFormalParameters" then
      if kids.any (isOfModule src) then found else each alt start stop kids covers inside found
    else each alt start stop kids covers inside found
  | _ => found
where
  isOfModule (src : Array Nat) (n : ParseNode) : Bool := match Read.params src n with
    | .ok (ps, _) => ps.any fun | .slot (.target (.name "exports")) _ => true | _ => false
    | .error _ => false
  each (alt start stop : Nat) (kids covers : List ParseNode) (inside : Nat) (found : Array Place) : Array Place :=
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

/-- Each of the functions at its place. The two lists are in the same order, and a function that isn't found is left out. -/
def located : List Found → List Place → List (Found × Place)
  | f :: fs, ps => match ps.dropWhile fun p => !(p.func == f.source) with
    | p :: ps => (f, p) :: located fs ps
    | [] => located fs ps
  | [], _ => []

end ReactCompiler.Whole
