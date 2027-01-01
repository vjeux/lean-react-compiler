import ReactCompiler.Flow.Trees

/-!
# stabilizeBlockIds

The labels that are written get the numbers from 0 on, so that they don't change when something else in the function does (`StabilizeBlockIds.ts`).
-/

namespace ReactCompiler

open Std (TreeMap)

namespace StabilizeBlockIds

open Tree

variable {Op Ask : Type}

/-- The new number of each label. -/
abbrev Names := StateM (TreeMap Nat Nat)

def rename (l : Nat) : Names Nat := do
  match (← get)[l]? with
  | some n => return n
  | none => modifyGet fun s => (s.size, s.insert l s.size)

mutual

/-- The labels that are written come first. -/
def Stmt.written : Stmt Op Ask → Names Unit
  | .instr _ => return
  | .terminal t l _ _ => do
    match l with
    | some l => if !l.implicit then discard (rename l.id)
    | none => pure ()
    Terminal.written t
  | .scope s body => do
    match s.earlyReturn with
    | some r => discard (rename r.label)
    | none => pure ()
    Stmt.allWritten body
  | .prunedScope _ body => Stmt.allWritten body

def Stmt.allWritten : List (Stmt Op Ask) → Names Unit
  | [] => return
  | s :: ss => do Stmt.written s; Stmt.allWritten ss

def Terminal.written : Terminal Op Ask → Names Unit
  | .break _ _ | .continue _ _ | .return _ | .throw _ => return
  | .switch _ _ cs => Case.allWritten cs
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => Stmt.allWritten b
  | .if _ _ y n => do Stmt.allWritten y; Stmt.someWritten n
  | .try b _ h => do Stmt.allWritten b; Stmt.allWritten h

def Stmt.someWritten : Option (List (Stmt Op Ask)) → Names Unit
  | some b => Stmt.allWritten b
  | none => return

def Case.allWritten : List (Case Op Ask) → Names Unit
  | [] => return
  | ⟨_, b⟩ :: cs => do Stmt.allWritten b; Case.allWritten cs

end

mutual

def stmt : Stmt Op Ask → Names (Stmt Op Ask)
  | .instr i => return .instr i
  | .terminal t l id loc => do
    let l ← l.mapM fun l => return { l with id := ← rename l.id }
    return .terminal (← terminal t) l id loc
  | .scope s body => do
    let earlyReturn ← s.earlyReturn.mapM fun r => return { r with label := ← rename r.label }
    return .scope { s with earlyReturn } (← stmts body)
  | .prunedScope s body => return .prunedScope s (← stmts body)

def stmts : List (Stmt Op Ask) → Names (List (Stmt Op Ask))
  | [] => return []
  | s :: ss => return (← stmt s) :: (← stmts ss)

def terminal : Terminal Op Ask → Names (Terminal Op Ask)
  | .break l how => return .break (← rename l) how
  | .continue l how => return .continue (← rename l) how
  | .return x => return .return x
  | .throw x => return .throw x
  | .switch ask x cs => return .switch ask x (← cases cs)
  | .doWhile body ask test => return .doWhile (← stmts body) ask test
  | .while ask test body => return .while ask test (← stmts body)
  | .for init ask test update body => return .for init ask test update (← stmts body)
  | .forOf init ask test body => return .forOf init ask test (← stmts body)
  | .forIn ask init body => return .forIn ask init (← stmts body)
  | .if ask x yes no => return .if ask x (← stmts yes) (← some? no)
  | .label body => return .label (← stmts body)
  | .try body x handler => return .try (← stmts body) x (← stmts handler)

def some? : Option (List (Stmt Op Ask)) → Names (Option (List (Stmt Op Ask)))
  | some b => return some (← stmts b)
  | none => return none

def cases : List (Case Op Ask) → Names (List (Case Op Ask))
  | [] => return []
  | ⟨x, body⟩ :: rest => return ⟨x, ← stmts body⟩ :: (← cases rest)

end

end StabilizeBlockIds

open StabilizeBlockIds in
/-- One function, without the check. -/
def Tree.Function.stabilizeBlockIds {Op Ask : Type} (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  { f with body := ((do Stmt.allWritten f.body; stmts f.body).run {}).1 }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def stabilizeBlockIds (N : Knows M.Op M.Ask) (P : Program ((Graph.form M).either (Tree.form M))) : Program ((Graph.form M).either (Tree.form M)) := Tree.checked N P fun _ f => f.stabilizeBlockIds

/-- spec 002 FR1 -/
theorem StabilizeBlockIds.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program ((Graph.form M).either (Tree.form M))) :
    Correct mem L P (stabilizeBlockIds N P) := Tree.checked_correct hN P _

end

end ReactCompiler
