import ReactCompiler.Flow.Trees

/-!
# extractScopeDeclarationsFromDestructuring

`const { a, b } = o` can't be written when `b` is declared before the block that it's in, and `a` isn't. Then the pattern gets a new variable in place of `b`, and an assignment after it
writes `b` (`ExtractScopeDeclarationsFromDestructuring.ts`).
-/

namespace ReactCompiler

open Std (TreeSet)

namespace ExtractScopeDeclarationsFromDestructuring

open Tree

variable {Op Ask : Type}

structure State where
  /-- The variables that are declared before this place. -/
  declared : TreeSet Nat
  /-- The first number that no variable has. -/
  next : Nat
  /-- The first one that no statement has. -/
  nextId : Nat
  /-- The new variables. -/
  made : List Nat := []

abbrev M := StateM State

def declare (kind : Kind) (xs : List Place) : M Unit := if kind = .reassign then return else modify fun s => { s with declared := s.declared.insertMany (xs.map Place.decl) }

mutual

/-- What the instructions within a value declare. -/
def value : Value Op Ask → M Unit
  | .action (.store kind x _) | .action (.declare kind x) => declare kind [x]
  | .action (.op _ _ kind xs) => declare kind xs
  | .action (.load _) => return
  | .logical _ l r => do value l; value r
  | .conditional _ t y n => do value t; value y; value n
  | .sequence is v => do instrs is; value v
  | .optional _ _ ⟨_, _, v, _⟩ r => do value v; value r

def instrs : List (Instr Op Ask) → M Unit
  | [] => return
  | ⟨_, _, v, _⟩ :: is => do value v; instrs is

end

/-- An instruction that is a statement of its own. -/
def statement (isPattern : Op → Bool) (i : Instr Op Ask) : M (List (Stmt Op Ask)) := do
  match i.value with
  | .action (.op o args kind xs) =>
    if !isPattern o then value i.value; return [.instr i]
    let s ← get
    let old := xs.filter (s.declared.contains ·.decl)
    if old.isEmpty then declare kind xs; return [.instr i]
    if old.length = xs.length then return [.instr { i with value := .action (.op o args .reassign xs) }]
    let (xs, copies) := xs.foldr (init := (([] : List Place), ([] : List (Place × Place)))) fun x (xs, copies) =>
      if s.declared.contains x.decl then let t : Place := { x with id := s.next + xs.length, decl := s.next + xs.length }; (t :: xs, (x, t) :: copies) else (x :: xs, copies)
    modify fun s => { s with next := s.next + xs.length, nextId := s.nextId + copies.length, made := s.made ++ copies.map (·.2.decl) }
    declare kind xs
    return .instr { i with value := .action (.op o args kind xs) } :: copies.mapIdx fun n (x, t) => .instr { id := s.nextId + n, lvalue := none, value := .action (.store .reassign x t), loc := i.loc }
  | v => value v; return [.instr i]

section
variable (isPattern : Op → Bool)

mutual

def stmt : Stmt Op Ask → M (List (Stmt Op Ask))
  | .instr i => statement isPattern i
  | .terminal t l id loc => return [.terminal (← terminal t) l id loc]
  | .scope s body => do
    modify fun t => { t with declared := t.declared.insertMany (s.declarations.map (·.1.decl)) }
    return [.scope s (← stmts body)]
  | .prunedScope s body => return [.prunedScope s (← stmts body)]

def stmts : List (Stmt Op Ask) → M (List (Stmt Op Ask))
  | [] => return []
  | s :: ss => return (← stmt s) ++ (← stmts ss)

def terminal : Terminal Op Ask → M (Terminal Op Ask)
  | .break l how => return .break l how
  | .continue l how => return .continue l how
  | .return x => return .return x
  | .throw x => return .throw x
  | .switch ask x cs => return .switch ask x (← cases cs)
  | .doWhile body ask test => do
    let body ← stmts body
    value test
    return .doWhile body ask test
  | .while ask test body => do value test; return .while ask test (← stmts body)
  | .for init ask test update body => do
    value init; value test
    let body ← stmts body
    update.forM value
    return .for init ask test update body
  | .forOf init ask test body => do value init; value test; return .forOf init ask test (← stmts body)
  | .forIn ask init body => do value init; return .forIn ask init (← stmts body)
  | .if ask x yes no => return .if ask x (← stmts yes) (← some? no)
  | .label body => return .label (← stmts body)
  | .try body x handler => return .try (← stmts body) x (← stmts handler)

def some? : Option (List (Stmt Op Ask)) → M (Option (List (Stmt Op Ask)))
  | some b => return some (← stmts b)
  | none => return none

def cases : List (Case Op Ask) → M (List (Case Op Ask))
  | [] => return []
  | ⟨x, body⟩ :: rest => return ⟨x, ← stmts body⟩ :: (← cases rest)

end

end

end ExtractScopeDeclarationsFromDestructuring

open ExtractScopeDeclarationsFromDestructuring in
/-- One function, without the check. `isPattern` says which instructions are patterns. The second result are the new variables, with numbers from `next` on. -/
def Tree.Function.extractScopeDeclarationsFromDestructuring {Op Ask : Type} (isPattern : Op → Bool) (next : Nat) (f : Tree.Function Op Ask) : Tree.Function Op Ask × List Nat :=
  let (body, s) := (stmts isPattern f.body).run { declared := .ofList (f.params.map (·.place.decl)), next, nextId := Stmt.allIds f.body 0 }
  ({ f with body }, s.made)

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def extractScopeDeclarationsFromDestructuring (N : Knows M.Op M.Ask) (isPattern : M.Op → Bool) (P : Program ((Graph.form M).either (Tree.form M))) : Program ((Graph.form M).either (Tree.form M)) :=
  Tree.checked N P fun _ t => (t.extractScopeDeclarationsFromDestructuring isPattern t.nextVariable).1

/-- spec 002 FR1 -/
theorem ExtractScopeDeclarationsFromDestructuring.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (isPattern : M.Op → Bool)
    (P : Program ((Graph.form M).either (Tree.form M))) : Correct mem L P (extractScopeDeclarationsFromDestructuring N isPattern P) := Tree.checked_correct hN P _

end

end ReactCompiler
