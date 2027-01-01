import ReactCompiler.Flow.Checked

/-!
# mergeConsecutiveBlocks

Two blocks become one when a run always goes from the one to the other, and comes to the other one only from there (`MergeConsecutiveBlocks.ts`). Blocks of expressions stay as they are, since
the structure of the source is in them, and so does a block after a statement.

One thing is different from the original: a block whose instructions have a handler isn't put behind instructions without one. They would get it, too.
-/

namespace ReactCompiler

open Std (HashMap HashSet)

namespace MergeConsecutiveBlocks

open Graph

variable {Op Ask : Type}

/-- Which block a block has become a part of. -/
abbrev Merged := HashMap Nat Nat

/-- Where a block is now. The number of steps is at most that of the blocks. -/
def Merged.get (m : Merged) : Nat → Nat → Nat
  | 0, b => b
  | n + 1, b => match m[b]? with
    | some c => m.get n c
    | none => b

structure State (Op Ask : Type) where
  blocks : BlockMap Op Ask
  merged : Merged := {}
  /-- The blocks after a statement, as far as they were seen. -/
  after : HashSet Nat := {}

/-- An instruction that can throw. -/
def Instr.runs (i : Instr Op) : Bool := i.action matches .op ..

def visit (size : Nat) (s : State Op Ask) (id : Nat) : State Op Ask := match s.blocks[id]? with
  | none => s
  | some block =>
    let s := match block.last.fallthrough with
      | some f => { s with after := s.after.insert f }
      | none => s
    match block.preds, block.kind, s.after.contains id with
    | [p], .block, false =>
      let p := s.merged.get size p
      match s.blocks[p]? with
      | none => s
      | some pred =>
        if !(pred.last matches .goto ..) || pred.kind != .block || (block.last.handler.isSome && pred.instrs.any Instr.runs) then s
        else
          -- a phi with one operand is a copy
          let copies := block.phis.filterMap fun φ => φ.operands.head?.map fun (_, x) => ({ id := pred.lastId, lvalue := φ.place, action := .load x } : Instr Op)
          let whole := { pred with instrs := pred.instrs ++ copies ++ block.instrs, last := block.last, lastId := block.lastId, lastLoc := block.lastLoc }
          { s with blocks := (s.blocks.insert p whole).erase id, merged := s.merged.insert id p }
    | _, _, _ => s

end MergeConsecutiveBlocks

open MergeConsecutiveBlocks in
/-- One function, without the check. -/
def Graph.Function.mergeConsecutiveBlocks {Op Ask : Type} (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let size := f.blocks.length
  let s := f.blocks.foldl (fun s b => visit size s b.id) { blocks := Graph.blockMap f.blocks }
  let now := s.merged.get size
  let blocks := f.blocks.filterMap fun b => s.blocks[b.id]?
  let f := Graph.Function.markPredecessors { f with blocks := blocks.map fun b => { b with phis := b.phis.map fun φ => { φ with operands := φ.operands.map fun (p, x) => (now p, x) } } }
  { f with blocks := f.blocks.map fun b => { b with last := b.last.withFallthrough now } }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def mergeConsecutiveBlocks (P : Program (Graph.form M)) : Program (Graph.form M) := fun f => Graph.checked (.nothing M) (P f) (Graph.Function.mergeConsecutiveBlocks (P f))

/-- spec 002 FR1 -/
theorem MergeConsecutiveBlocks.correct {mem : Memory M} (hm : mem.Starts) (P : Program (Graph.form M)) : Correct mem (.equal M) P (mergeConsecutiveBlocks P) :=
  Graph.checked_correct (hm := hm) (Known.nothing_lawful (Likeness.equal_lawful M) _ hm.undefined) P _

end

end ReactCompiler
