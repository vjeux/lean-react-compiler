import ReactCompiler.Flow.Trees

/-!
# pruneUnusedLabels

A label to which no `break` or `continue` goes isn't written, and a statement that is only there for its label becomes the statements in it (`PruneUnusedLabels.ts`).
-/

namespace ReactCompiler

open Std (TreeSet)

namespace PruneUnusedLabels

open Tree

variable {Op Ask : Type}

/-- The labels that somebody uses, as far as they were seen. They come before the statement that has the label. -/
abbrev Labels := StateM (TreeSet Nat)

def label (x : Option Label) (used : TreeSet Nat) : Option Label := x.map fun l => if used.contains l.id then l else { l with implicit := true }

mutual

def stmt : Stmt Op Ask → Labels (List (Stmt Op Ask))
  | .instr i => return [.instr i]
  | .scope s body => return [.scope s (← stmts body)]
  | .prunedScope s body => return [.prunedScope s (← stmts body)]
  | .terminal t l id loc => do
    let t' ← terminal t
    let used ← get
    match t', l with
    | .label body, some l => if used.contains l.id then return [.terminal (.label body) (some l) id loc] else return body
    | .label body, none => return body
    | t, l => return [.terminal t (label l used) id loc]

def stmts : List (Stmt Op Ask) → Labels (List (Stmt Op Ask))
  | [] => return []
  | s :: rest => return (← stmt s) ++ (← stmts rest)

def terminal : Terminal Op Ask → Labels (Terminal Op Ask)
  | .break l how => do
    if how = .labeled then modify (·.insert l)
    return .break l how
  | .continue l how => do
    if how = .labeled then modify (·.insert l)
    return .continue l how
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

def some? : Option (List (Stmt Op Ask)) → Labels (Option (List (Stmt Op Ask)))
  | some b => return some (← stmts b)
  | none => return none

def cases : List (Case Op Ask) → Labels (List (Case Op Ask))
  | [] => return []
  | ⟨x, body⟩ :: rest => return ⟨x, ← stmts body⟩ :: (← cases rest)

end

end PruneUnusedLabels

/-- One function, without the check. -/
def Tree.Function.pruneUnusedLabels {Op Ask : Type} (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := ((PruneUnusedLabels.stmts f.body).run {}).1 }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def pruneUnusedLabels (N : Knows M.Op M.Ask) (P : Program ((Graph.form M).either (Tree.form M))) : Program ((Graph.form M).either (Tree.form M)) := Tree.checked N P fun _ f => f.pruneUnusedLabels

/-- spec 002 FR1 -/
theorem PruneUnusedLabels.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program ((Graph.form M).either (Tree.form M))) :
    Correct mem L P (pruneUnusedLabels N P) := Tree.checked_correct hN P _

end

end ReactCompiler
