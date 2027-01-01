import ReactCompiler.Flow.Checked

/-!
# rewriteInstructionKindsBasedOnReassignment

Says anew with which word each variable is written (`RewriteInstructionKindsBasedOnReassignment.ts`). The first write of a variable declares it, with `const` if it's the only one and with
`let` otherwise, and all others are assignments. After `deadCodeElimination` the declaration of the source can be gone, and a variable that was written again can have only one write left.
-/

namespace ReactCompiler

open Graph

namespace RewriteInstructionKindsBasedOnReassignment

variable {Op Ask : Type} (named : Nat → Bool)

/-- The variables of the source that an instruction writes. -/
def targets (i : Instr Op) : List Nat := (i.action.targets.filter (named ·.decl)).map Place.decl

/-- Those that have their declaration before the first instruction. -/
def declared (f : Function Op Ask) : Std.TreeSet Nat := .ofList (((f.context ++ f.params.map (·.place)).filter (named ·.decl)).map Place.decl)

/-- Those that are written again after their declaration. -/
def again (f : Function Op Ask) : Std.TreeSet Nat :=
  ((f.blocks.flatMap Block.instrs).foldl (init := (declared named f, ({} : Std.TreeSet Nat))) fun (seen, again) i =>
    (targets named i).foldl (fun (seen, again) x => if seen.contains x then (seen, again.insert x) else (seen.insert x, again)) (seen, again)).2

def instr (isExpression : Bool) (again seen : Std.TreeSet Nat) (i : Instr Op) : Except String (Instr Op × Std.TreeSet Nat) := do
  let xs := targets named i
  let first (kind : Kind) : Kind := if xs.any again.contains then .let else kind
  let isNew := xs.all (!seen.contains ·)
  let seen := seen.insertMany xs
  match i.action with
  | .declare kind x =>
    if !isNew then throw s!"{x.id} is declared after it was written"
    return ({ i with action := .declare (first kind) x }, seen)
  | .store kind x y => return ({ i with action := .store (if xs.isEmpty then kind else if isNew then first .const else .reassign) x y }, seen)
  | .op o args _ ts =>
    if ts.isEmpty then return (i, seen)
    -- temporary variables are new ones
    if isNew then
      if isExpression && !xs.isEmpty then throw "the declaration of a variable is gone, and it's written within an expression"
      return ({ i with action := .op o args (first .const) ts }, seen)
    if xs.length = ts.length && xs.all seen.contains then return ({ i with action := .op o args .reassign ts }, seen)
    throw s!"instruction {i.id} writes new variables and others"
  | .load _ => return (i, seen)

end RewriteInstructionKindsBasedOnReassignment

open RewriteInstructionKindsBasedOnReassignment in
/-- One function, without the check. `named` says which variables have a name in the source. -/
def Graph.Function.rewriteInstructionKindsBasedOnReassignment {Op Ask : Type} (named : Nat → Bool) (f : Graph.Function Op Ask) : Except String (Graph.Function Op Ask) := do
  let written := again named f
  let (blocks, _) ← f.blocks.foldlM (init := (([] : List (Block Op Ask)), declared named f)) fun (out, seen) b => do
    let (instrs, seen) ← b.instrs.foldlM (init := (([] : List (Graph.Instr Op)), seen)) fun (is, seen) i => do
      let (i, seen) ← instr named (b.kind matches .value) written seen i
      return (i :: is, seen)
    return ({ b with instrs := instrs.reverse } :: out, seen)
  return { f with blocks := blocks.reverse }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def rewriteInstructionKindsBasedOnReassignment (N : Knows M.Op M.Ask) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f =>
  Graph.checked N false (P f) (match Graph.Function.rewriteInstructionKindsBasedOnReassignment (named f) (P f) with
    | .ok g => g
    | .error _ => P f)

/-- spec 002 FR1 -/
theorem RewriteInstructionKindsBasedOnReassignment.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) :
    Correct mem L P (rewriteInstructionKindsBasedOnReassignment N named P) := Graph.checked_correct false hN P _

end

end ReactCompiler
