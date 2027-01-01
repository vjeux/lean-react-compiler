import Std.Data.HashMap
import Std.Data.HashSet
import Facts.Syntax.Tree

/-!
# Which variable a name stands for

`resolve` gives each variable that is declared in a function, or in one within it, a name that no other one has, and says of each what the compiler has to know. Names of variables that
are declared outside stay as they are.

Nothing here has to be trusted: what the compiler makes of the source is checked against the source (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Facts.Syntax
open Std (HashMap HashSet)

/-- How a variable is declared. -/
inductive Declared where
  | param | var | let | const | function | class | caught
  /-- The name of a function expression, which only that function itself can use. -/
  | own
deriving DecidableEq, Repr, Inhabited

structure Variable where
  /-- Its name in the source. Functions get their names from it. -/
  original : String
  declared : Declared
  /-- Whether it's written after its declaration. -/
  isReassigned : Bool := false
  /-- Whether a function within the one that declares it uses it. -/
  isCaptured : Bool := false
  /-- Whether it is the variable of a `for (let …)`. There is a new one for each time around. -/
  isOfLoop : Bool := false
  /-- How many functions there are around its declaration. -/
  depth : Nat := 0
deriving Repr, Inhabited

/-- A variable that a function captures and somebody writes later. Both use the same one, so it has a place of its own. -/
def Variable.isShared (v : Variable) : Bool := v.isReassigned && v.isCaptured

/-- What is known of the variables, by their new names. -/
abbrev Variables := HashMap String Variable

/-- An object literal. Its methods go to `func`, since each of them is a function of its own. -/
def _root_.Facts.Syntax.Visit.objectWith {m : Type → Type} [Monad m] (v : Visit m) (func : Func → m Func) (ps : List Property) : m Expr := .object <$> ps.mapM fun
  | .method k kind f => return .method (← v.key k) kind (← func f)
  | p => v.property p

namespace Scopes

/-! ## The names that are declared -/

mutual
partial def boundIn : Pattern → List String
  | .target (.name x) => [x]
  | .target _ => []
  | .object ps rest => ps.flatMap (fun | .mk _ p _ => boundIn p) ++ rest.elim [] boundIn
  | .array ps rest => boundInAll ps ++ rest.elim [] boundIn
partial def boundInAll (ps : List Slot) : List String := ps.flatMap fun | .hole => [] | .slot p _ => boundIn p
end

/-- The names that a list of statements declares for itself. -/
def lexical (ss : List Stmt) : List (String × Declared) := ss.flatMap fun
  | .decl .let_ ds => (boundInAll ds).map (·, .let)
  | .decl .const ds => (boundInAll ds).map (·, .const)
  | .func f => (f.name.toList).map (·, .function)
  | .class_ c => (c.name.toList).map (·, .class)
  | _ => []

/-- The names that are declared with `var`, in the whole function. -/
partial def varNames (s : Stmt) : List String :=
  let all (ss : List Stmt) := ss.flatMap varNames
  match s with
  | .decl .var ds => boundInAll ds
  | .block ss => all ss
  | .if_ _ a b => varNames a ++ b.elim [] varNames
  | .for_ start _ _ body => start.elim [] varNames ++ varNames body
  | .forIn start _ body | .forOf _ start _ body => (match start with | .decl .var p _ => boundIn p | _ => []) ++ varNames body
  | .while_ _ body | .doWhile body _ | .labelled _ body | .with_ _ body => varNames body
  | .try_ body handler finalizer => all body ++ handler.elim [] (all ·.body) ++ finalizer.elim [] all
  | .switch _ cases => cases.flatMap (all ·.body)
  | _ => []

/-! ## Every name that occurs -/

mutual
partial def namesVisit (_ : Unit) : Visit (StateM (HashSet String)) where
  expr e := do
    match e with
    | .name x => modify (·.insert x)
    | .func f => f.name.forM fun x => modify (·.insert x)
    | .class_ c => c.name.forM fun x => modify (·.insert x)
    | _ => pure ()
    (namesVisit ()).inExpr e
  stmt s := do
    match s with
    | .func f => f.name.forM fun x => modify (·.insert x)
    | .class_ c => c.name.forM fun x => modify (·.insert x)
    | _ => pure ()
    (namesVisit ()).inStmt s
  stmts ss := ss.mapM (namesVisit ()).stmt
  target
    | .name x => do modify (·.insert x); return .name x
    | e => (namesVisit ()).inExpr e
end

/-! ## New names -/

/-- What a name in the source stands for: the new name, and how many functions are around the declaration. -/
abbrev Scope := HashMap String (String × Nat)

structure Context where
  /-- From the inside to the outside. -/
  scopes : List Scope := []
  /-- How many functions there are around this place. -/
  depth : Nat := 0

structure State where
  variables : Variables := {}
  /-- The names that occur somewhere. -/
  names : HashSet String
  /-- Those that stand for a variable that is declared outside, at least once. None of them can be the new name of another variable. -/
  outside : HashSet String := {}

abbrev M := ReaderT Context (StateM State)

def find (x : String) : M (Option (String × Nat)) := return (← read).scopes.findSome? (·[x]?)

partial def fresh (x : String) (i : Nat := 0) : M String := do
  let s ← get
  if !s.variables.contains x && !s.outside.contains x then return x
  let y := s!"{x}_{i}"
  if s.variables.contains y || s.names.contains y then fresh x (i + 1) else return y

/-- Runs with some more variables. -/
def declaring {α : Type} (names : List (String × Declared)) (m : M α) (isOfLoop : Bool := false) : M α := do
  let depth := (← read).depth
  let mut scope : Scope := {}
  for (x, declared) in names do
    unless scope.contains x do
      let y ← fresh x
      modify fun s => { s with variables := s.variables.insert y { original := x, declared, isOfLoop, depth } }
      scope := scope.insert x (y, depth)
  withReader (fun c => { c with scopes := scope :: c.scopes }) m

/-- The name of a variable that is used here. -/
def use (x : String) (writes : Bool := false) : M String := do
  match ← find x with
  | none => modify fun s => { s with outside := s.outside.insert x }; return x
  | some (y, depth) =>
    let inside := decide (depth < (← read).depth)
    modify fun s => { s with variables := s.variables.modify y fun v => { v with isReassigned := v.isReassigned || writes, isCaptured := v.isCaptured || inside } }
    return y

/-- What is assigned is a use that writes. A declaration isn't, but for `var`, whose variable is there from the start. -/
def rename (declares : Bool) (x : String) : M String := do
  match declares, ← find x with
  | true, some (y, _) =>
    if (((← get).variables[y]?).map (·.declared)) == some .var then use x (writes := true) else return y
  | _, _ => use x (writes := true)

mutual

partial def exprV (_ : Unit) : Visit M where
  expr := expr
  stmt := stmt
  stmts := block
  target
    | .name x => .name <$> use x (writes := true)
    | e => (exprV ()).inExpr e

/-- The same for what declares variables. -/
partial def declV (_ : Unit) : Visit M := { exprV () with
  target
    | .name x => .name <$> rename true x
    | e => (exprV ()).inExpr e }

partial def expr (e : Expr) : M Expr := match e with
  | .name x => .name <$> use x
  | .func f => .func <$> func f (isExpr := true)
  | .object ps => (exprV ()).objectWith (func · (isExpr := false)) ps
  | e => (exprV ()).inExpr e

partial def func (f : Func) (isExpr : Bool) : M Func := do
  let own := if isExpr then f.name.toList.map (·, Declared.own) else []
  withReader (fun c => { c with depth := c.depth + 1 }) <| declaring own do
    let params := (boundInAll f.params ++ f.rest.elim [] boundIn).map (·, Declared.param)
    let functions := (lexical f.body).filter (·.2 == .function)
    let others := (lexical f.body).filter (·.2 != .function)
    let vars := (f.body.flatMap varNames).map (·, Declared.var)
    declaring params do
      let slots ← (declV ()).slots f.params
      let rest ← (declV ()).patternMaybe f.rest
      -- What the body declares isn't there for the parameters. A `var` or a function with the name of a parameter is that variable.
      let isParam (x : String × Declared) := params.any (·.1 == x.1)
      declaring ((functions ++ others ++ vars).filter (!isParam ·)) do
        -- A declaration is renamed where it stands.
        return { f with params := slots, rest, body := ← f.body.mapM stmt }

partial def block (ss : List Stmt) : M (List Stmt) := declaring (lexical ss) (ss.mapM stmt)

partial def stmt (s : Stmt) : M Stmt := match s with
  | .func f => do
    let f' ← func f (isExpr := false)
    return .func { f' with name := ← f.name.mapM (rename true) }
  | .decl kind ds => .decl kind <$> ds.mapM fun
    | .hole => return .hole
    | .slot p init => do
      -- `let x;` declares, and `var x;` does nothing.
      match kind, init, p with
      | .var, none, .target (.name x) => return .slot (.target (.name ((← find x).elim x (·.1)))) none
      | _, _, _ => return .slot (← (declV ()).pattern p) (← maybe expr init)
  | .block ss => .block <$> block ss
  | .for_ (some (.decl kind ds)) test step body => do
    let names := if kind == .var then [] else (boundInAll ds).map (·, if kind == .const then Declared.const else .let)
    declaring names (isOfLoop := true) do
      return .for_ (some (← stmt (.decl kind ds))) (← maybe expr test) (← maybe expr step) (← stmt body)
  | .forIn (.decl kind p init) e body => inLoop kind p init e body .forIn
  | .forOf a (.decl kind p init) e body => inLoop kind p init e body (.forOf a)
  | .switch e cases => do
    let e ← expr e
    declaring (lexical (cases.flatMap (·.body))) do
      return .switch e (← cases.mapM fun c => return ⟨← maybe expr c.test, ← c.body.mapM stmt⟩)
  | .try_ body handler finalizer => do
    let body ← block body
    let handler ← handler.mapM fun h =>
      declaring (h.param.elim [] fun p => (boundIn p).map (·, .caught)) do
        return ⟨← (declV ()).patternMaybe h.param, ← block h.body⟩
    return .try_ body handler (← finalizer.mapM block)
  | s => (exprV ()).inStmt s
where
  inLoop (kind : DeclKind) (p : Pattern) (init : Option Expr) (e : Expr) (body : Stmt) (make : ForStart → Expr → Stmt → Stmt) : M Stmt := do
    let names := if kind == .var then [] else (boundIn p).map (·, if kind == .const then Declared.const else .let)
    -- The names are there for `e`, too, as other variables that never get a value.
    let used := (((namesVisit ()).expr e).run {}).2
    let e ← declaring (names.filter (used.contains ·.1)) (expr e)
    declaring names do
      return make (.decl kind (← (declV ()).pattern p) (← maybe expr init)) e (← stmt body)

end

end Scopes

/-- A function with a name of its own for each variable, and what is known of them. -/
def resolve (f : Func) (isExpr : Bool) : Func × Variables :=
  let names := (((Scopes.namesVisit ()).func f).run {}).2
  -- The first time shows which names stand for something outside.
  let (_, s) := ((Scopes.func f isExpr).run {}).run { names }
  let (f, s) := ((Scopes.func f isExpr).run {}).run { names, outside := s.outside }
  (f, s.variables)

end ReactCompiler.Code
