import ReactCompiler.Flow.MergeConsecutiveBlocks

/-!
# pruneMaybeThrows

A block in which nothing can throw needs no handler (`PruneMaybeThrows.ts`). When no block needs a handler any more, no run comes to it, and it is left out with its `try`.

Which instructions never throw is up to `Knows.calm`. In the original it's every array and every object, also `[...a]`, which throws when `a` can't be iterated.
-/

namespace ReactCompiler

open Std (TreeMap)

namespace PruneMaybeThrows

open Graph

variable {Op Ask : Type}

/-- As in the original, reading a variable counts as something that can throw. -/
def mayThrow (calm : Op → Bool) (i : Instr Op) : Bool := match i.action with
  | .op o _ _ _ => !calm o
  | _ => true

/-- The blocks without the handlers that they don't need, and for the block after each of them the one that the run came from. -/
def prune (calm : Op → Bool) (f : Function Op Ask) : Function Op Ask × TreeMap Nat Nat :=
  let (sources, blocks) := f.blocks.foldl (init := (({} : TreeMap Nat Nat), ([] : List (Block Op Ask)))) fun (sources, out) b => match b.last with
    | .maybeThrow next _ =>
      if b.instrs.any (mayThrow calm) then (sources, b :: out) else (sources.insert next (sources.getD b.id b.id), { b with last := .maybeThrow next none } :: out)
    | _ => (sources, b :: out)
  ({ f with blocks := blocks.reverse }, sources)

end PruneMaybeThrows

open PruneMaybeThrows in
/-- One function, without the check. -/
def Graph.Function.pruneMaybeThrows {Op Ask : Type} (calm : Op → Bool) (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let (g, sources) := prune calm f
  if sources.isEmpty then f
  else
    let g := g.cleanUp.mergeConsecutiveBlocks
    { g with blocks := g.blocks.map fun b => { b with phis := b.phis.map fun φ => { φ with operands := φ.operands.map fun (p, x) => (if b.preds.contains p then p else sources.getD p p, x) } } }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def pruneMaybeThrows (N : Knows M.Op M.Ask) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f => Graph.checked N false (P f) (Graph.Function.pruneMaybeThrows N.calm (P f))

/-- spec 002 FR1 -/
theorem PruneMaybeThrows.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program (Graph.form M)) : Correct mem L P (pruneMaybeThrows N P) :=
  Graph.checked_correct false hN P _

end

end ReactCompiler
