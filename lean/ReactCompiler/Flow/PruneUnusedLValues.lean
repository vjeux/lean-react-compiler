import ReactCompiler.Flow.Trees

/-!
# pruneUnusedLValues

An instruction whose value nobody uses has no variable for it (`PruneTemporaryLValues.ts`).
-/

namespace ReactCompiler

open Std (TreeSet)

namespace PruneUnusedLValues

open Tree

variable {Op Ask : Type}

/-- The variables that are used or written after this place. The function is gone through from its end, in the order in which its parts are written. -/
abbrev Later := StateM (TreeSet Nat)

def use (xs : List Place) : Later Unit := modify (·.insertMany (xs.map Place.decl))

section
variable (named : Nat → Bool)

mutual

def value : Value Op Ask → Later (Value Op Ask)
  | .action a => do use a.reads; return .action a
  | .logical ask l r => do
    let r ← value r
    return .logical ask (← value l) r
  | .conditional ask t y n => do
    let n ← value n
    let y ← value y
    return .conditional ask (← value t) y n
  | .sequence is v => do
    let v ← value v
    return .sequence (← instrs is) v
  | .optional o ask i r => do
    let r ← value r
    return .optional o ask (← instr i) r

def instr : Instr Op Ask → Later (Instr Op Ask)
  | ⟨id, none, v, loc⟩ => return ⟨id, none, ← value v, loc⟩
  | ⟨id, some x, v, loc⟩ => do
    let isUsed := named x.decl || (← get).contains x.decl
    modify (·.insert x.decl)
    return ⟨id, if isUsed then some x else none, ← value v, loc⟩

def instrs : List (Instr Op Ask) → Later (List (Instr Op Ask))
  | [] => return []
  | i :: is => do
    let is ← instrs is
    return (← instr i) :: is

end

mutual

def stmt : Stmt Op Ask → Later (Stmt Op Ask)
  | .instr i => return .instr (← instr named i)
  | .terminal t l id loc => return .terminal (← terminal t) l id loc
  | .scope s body => return .scope s (← stmts body)
  | .prunedScope s body => return .prunedScope s (← stmts body)

def stmts : List (Stmt Op Ask) → Later (List (Stmt Op Ask))
  | [] => return []
  | s :: ss => do
    let ss ← stmts ss
    return (← stmt s) :: ss

def terminal : Terminal Op Ask → Later (Terminal Op Ask)
  | .break l how => return .break l how
  | .continue l how => return .continue l how
  | .return x => do use [x]; return .return x
  | .throw x => do use [x]; return .throw x
  | .switch ask x cs => do
    let cs ← cases cs
    use [x]
    return .switch ask x cs
  | .doWhile body ask test => do
    let test ← value named test
    return .doWhile (← stmts body) ask test
  | .while ask test body => do
    let body ← stmts body
    return .while ask (← value named test) body
  | .for init ask test update body => do
    let update ← update.mapM (value named)
    let body ← stmts body
    let test ← value named test
    return .for (← value named init) ask test update body
  | .forOf init ask test body => do
    let body ← stmts body
    let test ← value named test
    return .forOf (← value named init) ask test body
  | .forIn ask init body => do
    let body ← stmts body
    return .forIn ask (← value named init) body
  | .if ask x yes no => do
    let no ← some? no
    let yes ← stmts yes
    use [x]
    return .if ask x yes no
  | .label body => return .label (← stmts body)
  | .try body x handler => do
    let handler ← stmts handler
    return .try (← stmts body) x handler

def some? : Option (List (Stmt Op Ask)) → Later (Option (List (Stmt Op Ask)))
  | some b => return some (← stmts b)
  | none => return none

def cases : List (Case Op Ask) → Later (List (Case Op Ask))
  | [] => return []
  | ⟨x, body⟩ :: rest => do
    let rest ← cases rest
    let body ← stmts body
    use x.toList
    return ⟨x, body⟩ :: rest

end

end

end PruneUnusedLValues

/-- One function, without the check. `named` says which variables have a name in the source. -/
def Tree.Function.pruneUnusedLValues {Op Ask : Type} (named : Nat → Bool) (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  { f with body := ((PruneUnusedLValues.stmts named f.body).run {}).1 }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def pruneUnusedLValues (N : Knows M.Op M.Ask) (named : M.Fn → Nat → Bool) (P : Program ((Graph.form M).either (Tree.form M))) : Program ((Graph.form M).either (Tree.form M)) :=
  Tree.checked N P fun f t => t.pruneUnusedLValues (named f)

/-- spec 002 FR1 -/
theorem PruneUnusedLValues.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (named : M.Fn → Nat → Bool) (P : Program ((Graph.form M).either (Tree.form M))) :
    Correct mem L P (pruneUnusedLValues N named P) := Tree.checked_correct hN P _

end

end ReactCompiler
