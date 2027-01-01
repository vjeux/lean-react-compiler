import ReactCompiler.Flow.Trees

/-!
# propagateEarlyReturns

A `return` within a block that is remembered (`PropagateEarlyReturns.ts`). The block can't return, since it has to put what it made into the cache first. So it notes the value and jumps to
its own end, and the function returns after it. When the block is skipped, what it noted comes from the cache, and the function returns, too.

One thing is different from the original. There the variable for the value begins with a certain symbol, and the function returns when it has another value. But `return value` can also return
that symbol, which anybody can get. So a second variable says whether to return.
-/

namespace ReactCompiler

/-- A question with a constant for yes and one for no, and the instructions that give them. -/
structure Flag (Op Ask : Type) where
  ask : Ask
  yes : Op
  no : Op

namespace PropagateEarlyReturns

open Tree

variable {Op Ask : Type}

structure State where
  nextVar : Nat
  nextLabel : Nat
  /-- For statements. -/
  nextId : Nat

abbrev M := StateM State

def variable_ : M Place := modifyGet fun s => ({ id := s.nextVar }, { s with nextVar := s.nextVar + 1 })

def label : M Nat := modifyGet fun s => (s.nextLabel, { s with nextLabel := s.nextLabel + 1 })

def number : M Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

/-- Writes a constant into a variable. -/
def write (o : Op) (kind : Kind) (x : Place) : M (List (Stmt Op Ask)) := do
  let t ← variable_
  return [.instr ⟨← number, some t, .action (.op o []), {}⟩, .instr ⟨← number, none, .action (.store kind x t), {}⟩]

section
variable (flag : Flag Op Ask)

mutual

/-- Within a block that is remembered. `r` is how that one returns, as soon as somebody in it does. -/
def stmt : Stmt Op Ask → Option (EarlyReturn Ask) → M (List (Stmt Op Ask) × Option (EarlyReturn Ask))
  | .instr i, r => return ([.instr i], r)
  | .scope s body, r => do
    if s.earlyReturn.isSome then return ([.scope s body], r)
    let (body, r) ← stmts body r
    return ([.scope s body], r)
  | .prunedScope s body, r => do
    let (body, r) ← stmts body r
    return ([.prunedScope s body], r)
  | .terminal (.return x) _ _ loc, r => do
    let r ← match r with
      | some r => pure r
      | none => pure { ask := flag.ask, test := ← variable_, value := ← variable_, label := ← label, loc := x.loc }
    return (.instr ⟨← number, none, .action (.store .reassign r.value x), loc⟩ :: (← write flag.yes .reassign r.test) ++ [.terminal (.break r.label .labeled) none (← number) loc], some r)
  | .terminal t l id loc, r => do
    let (t, r) ← terminal t r
    return ([.terminal t l id loc], r)

def stmts : List (Stmt Op Ask) → Option (EarlyReturn Ask) → M (List (Stmt Op Ask) × Option (EarlyReturn Ask))
  | [], r => return ([], r)
  | s :: rest, r => do
    let (s, r) ← stmt s r
    let (rest, r) ← stmts rest r
    return (s ++ rest, r)

def terminal : Terminal Op Ask → Option (EarlyReturn Ask) → M (Terminal Op Ask × Option (EarlyReturn Ask))
  | .break l how, r => return (.break l how, r)
  | .continue l how, r => return (.continue l how, r)
  | .return x, r => return (.return x, r)
  | .throw x, r => return (.throw x, r)
  | .switch ask x cs, r => do let (cs, r) ← cases cs r; return (.switch ask x cs, r)
  | .doWhile body ask test, r => do let (body, r) ← stmts body r; return (.doWhile body ask test, r)
  | .while ask test body, r => do let (body, r) ← stmts body r; return (.while ask test body, r)
  | .for init ask test update body, r => do let (body, r) ← stmts body r; return (.for init ask test update body, r)
  | .forOf init ask test body, r => do let (body, r) ← stmts body r; return (.forOf init ask test body, r)
  | .forIn ask init body, r => do let (body, r) ← stmts body r; return (.forIn ask init body, r)
  | .if ask x yes no, r => do
    let (yes, r) ← stmts yes r
    let (no, r) ← some? no r
    return (.if ask x yes no, r)
  | .label body, r => do let (body, r) ← stmts body r; return (.label body, r)
  | .try body x handler, r => do
    let (body, r) ← stmts body r
    let (handler, r) ← stmts handler r
    return (.try body x handler, r)

def some? : Option (List (Stmt Op Ask)) → Option (EarlyReturn Ask) → M (Option (List (Stmt Op Ask)) × Option (EarlyReturn Ask))
  | some b, r => do let (b, r) ← stmts b r; return (some b, r)
  | none, r => return (none, r)

def cases : List (Case Op Ask) → Option (EarlyReturn Ask) → M (List (Case Op Ask) × Option (EarlyReturn Ask))
  | [], r => return ([], r)
  | ⟨x, body⟩ :: rest, r => do
    let (body, r) ← stmts body r
    let (rest, r) ← cases rest r
    return (⟨x, body⟩ :: rest, r)

end

mutual

/-- Outside of all blocks that are remembered. -/
def outside : Stmt Op Ask → M (Stmt Op Ask)
  | .instr i => return .instr i
  | .scope s body => do
    if s.earlyReturn.isSome then return .scope s body
    let (body, r) ← stmts flag body none
    match r with
    | none => return .scope s body
    | some r =>
      let first ← write flag.no .let r.test
      let body := .instr ⟨← number, none, .action (.declare .let r.value), r.loc⟩ :: first ++ [.terminal (.label body) (some ⟨r.label, false⟩) (← number) r.loc]
      return .scope { s with earlyReturn := some r, declarations := s.declarations ++ [(r.value, s.id), (r.test, s.id)] } body
  | .prunedScope s body => return .prunedScope s (← outsides body)
  | .terminal t l id loc => return .terminal (← outsideTerminal t) l id loc

def outsides : List (Stmt Op Ask) → M (List (Stmt Op Ask))
  | [] => return []
  | s :: rest => return (← outside s) :: (← outsides rest)

def outsideTerminal : Terminal Op Ask → M (Terminal Op Ask)
  | .break l how => return .break l how
  | .continue l how => return .continue l how
  | .return x => return .return x
  | .throw x => return .throw x
  | .switch ask x cs => return .switch ask x (← outsideCases cs)
  | .doWhile body ask test => return .doWhile (← outsides body) ask test
  | .while ask test body => return .while ask test (← outsides body)
  | .for init ask test update body => return .for init ask test update (← outsides body)
  | .forOf init ask test body => return .forOf init ask test (← outsides body)
  | .forIn ask init body => return .forIn ask init (← outsides body)
  | .if ask x yes no => return .if ask x (← outsides yes) (← outsideSome no)
  | .label body => return .label (← outsides body)
  | .try body x handler => return .try (← outsides body) x (← outsides handler)

def outsideSome : Option (List (Stmt Op Ask)) → M (Option (List (Stmt Op Ask)))
  | some b => return some (← outsides b)
  | none => return none

def outsideCases : List (Case Op Ask) → M (List (Case Op Ask))
  | [] => return []
  | ⟨x, body⟩ :: rest => return ⟨x, ← outsides body⟩ :: (← outsideCases rest)

end

end

end PropagateEarlyReturns

/-- One function, without the check. -/
def Tree.Function.propagateEarlyReturns {Op Ask : Type} (flag : Flag Op Ask) (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  let nextLabel := (Tree.Stmt.allLabels f.body).foldl (fun n l => max n (l + 1)) 0
  { f with body := ((PropagateEarlyReturns.outsides flag f.body).run { nextVar := f.nextVariable, nextLabel, nextId := Tree.Stmt.allIds f.body 0 }).1 }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def propagateEarlyReturns (N : Knows M.Op M.Ask) (flag : Flag M.Op M.Ask) (P : Program ((Graph.form M).either (Tree.form M))) : Program ((Graph.form M).either (Tree.form M)) :=
  Tree.checked N P fun _ f => f.propagateEarlyReturns flag

/-- spec 002 FR1 -/
theorem PropagateEarlyReturns.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (flag : Flag M.Op M.Ask) (P : Program ((Graph.form M).either (Tree.form M))) :
    Correct mem L P (propagateEarlyReturns N flag P) := Tree.checked_correct hN P _

end

end ReactCompiler
