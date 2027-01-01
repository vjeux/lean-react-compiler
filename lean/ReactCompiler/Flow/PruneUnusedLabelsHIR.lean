import ReactCompiler.Flow.MergeConsecutiveBlocks

/-!
# pruneUnusedLabelsHIR

A statement with a label to which nobody jumps is no statement of its own (`PruneUnusedLabelsHIR.ts`): the block before it, its own one and the one after it become one.
-/

namespace ReactCompiler

namespace PruneUnusedLabelsHIR

open Graph

variable {Op Ask : Type}

structure State (Op Ask : Type) where
  blocks : BlockMap Op Ask
  /-- Which block a block after a label has become a part of. -/
  merged : MergeConsecutiveBlocks.Merged := {}

def visit (size : Nat) (s : State Op Ask) (b : Block Op Ask) : State Op Ask := match b.last with
  | .label next after =>
    let id := s.merged.get size b.id
    match s.blocks[id]?, s.blocks[next]?, s.blocks[after]? with
    | some first, some inside, some rest =>
      let instrs := first.instrs ++ inside.instrs
      if !(inside.last matches .goto .break _) || inside.last.successors != [after] || inside.kind != .block || rest.kind != .block || !inside.phis.isEmpty || !rest.phis.isEmpty
          || inside.preds != [b.id] || rest.preds != [next] || (rest.last.handler.isSome && instrs.any MergeConsecutiveBlocks.Instr.runs) then s
      else
        let whole := { first with instrs := instrs ++ rest.instrs, last := rest.last, lastId := rest.lastId, lastLoc := rest.lastLoc }
        { s with blocks := ((s.blocks.insert id whole).erase next).erase after, merged := s.merged.insert after id }
    | _, _, _ => s
  | _ => s

end PruneUnusedLabelsHIR

open PruneUnusedLabelsHIR in
/-- One function, without the check. -/
def Graph.Function.pruneUnusedLabelsHIR {Op Ask : Type} (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let size := f.blocks.length
  let s := f.blocks.foldl (visit size) { blocks := Graph.blockMap f.blocks }
  let now := s.merged.get size
  { f with blocks := f.blocks.filterMap fun b => (s.blocks[b.id]?).map fun b => { b with
      preds := b.preds.map now
      phis := b.phis.map fun φ => { φ with operands := φ.operands.map fun (p, x) => (now p, x) }
      last := b.last.withFallthrough now } }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def pruneUnusedLabelsHIR (N : Knows M.Op M.Ask) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f => Graph.checked N false (P f) (Graph.Function.pruneUnusedLabelsHIR (P f))

/-- spec 002 FR1 -/
theorem PruneUnusedLabelsHIR.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program (Graph.form M)) : Correct mem L P (pruneUnusedLabelsHIR N P) :=
  Graph.checked_correct false hN P _

end

end ReactCompiler
