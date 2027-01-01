import ReactCompiler.Flow.Order

/-!
# What a run comes to in any case

A block *post-dominates* another one when every run that comes from there to the end of the function goes through it (`Dominator.ts`). The passes that decide use it, and nobody has to trust
it.
-/

namespace ReactCompiler.Graph.Function

open Std (TreeMap TreeSet)

variable {Op Ask : Type}

/-- For each block: the first one after it that every run from there to the end goes through. -/
structure PostDominators where
  /-- The number that stands for the end of the function. -/
  exit : Nat
  /-- A block from which no run comes to the end has itself. -/
  next : TreeMap Nat Nat

/-- All that comes to `b`, against the jumps: a block comes before those that go to it, except in a loop. -/
def backwards (preds : Nat → List Nat) : Nat → Nat → TreeSet Nat × List Nat → TreeSet Nat × List Nat
  | 0, _, s => s
  | n + 1, b, (seen, out) =>
    if seen.contains b then (seen, out)
    else
      let (seen, out) := (preds b).foldl (fun s p => backwards preds n p s) (seen.insert b, out)
      (seen, b :: out)

/-- The first one that both come to. Each goes to one with a smaller number. -/
def meet (next : Array Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => if a = b then a else if b < a then meet next n (next.getD a 0) b else meet next n a (next.getD b 0)

/-- With `thrown` a function also ends where it throws (`computePostDominatorTree`). -/
def postDominators (thrown : Bool) (f : Function Op Ask) : PostDominators :=
  let exit := f.nextBlock
  let blocks := blockMap f.blocks
  let ends (b : Block Op Ask) : Bool := match b.last with
    | .return .. => true
    | .throw _ => thrown
    | _ => false
  let last := (f.blocks.filter ends).map Block.id
  let order := (backwards (fun b => if b = exit then last else ((blocks[b]?).map Block.preds).getD []) (f.blocks.length + 2) exit ({}, [])).2.toArray
  let size := order.size
  let index : TreeMap Nat Nat := TreeMap.ofList (order.toList.zipIdx)
  let after : Array (List Nat) := order.map fun b => match blocks[b]? with
    | some b => (if ends b then [0] else []) ++ b.last.successors.filterMap (index[·]?)
    | none => []
  -- `size` is for those that aren't known yet
  let round (next : Array Nat) : Array Nat := (List.range size).tail.foldl (init := next) fun next b =>
    match (after.getD b []).filter fun c => next.getD c size < size with
    | [] => next
    | c :: cs => next.set! b (cs.foldl (meet next (2 * size)) c)
  let rec go : Nat → Array Nat → Array Nat
    | 0, next => next
    | n + 1, next => let new := round next; if new = next then next else go n new
  let next := go size ((Array.replicate size size).set! 0 0)
  let known : TreeMap Nat Nat := TreeMap.ofList ((next.toList.zip order.toList).map fun (c, b) => (b, order.getD c b))
  { exit, next := f.blocks.foldl (fun m b => if m.contains b.id then m else m.insert b.id b.id) known }

/-- The blocks that every run goes through that returns something (`computeUnconditionalBlocks`). One that throws doesn't count. -/
def unconditionalBlocks (f : Function Op Ask) : TreeSet Nat :=
  let d := f.postDominators false
  let rec go : Nat → Nat → TreeSet Nat → TreeSet Nat
    | 0, _, s => s
    | n + 1, b, s =>
      let s := s.insert b
      match d.next[b]? with
      | some c => if c = b || c = d.exit then s else go n c s
      | none => s
  go (f.blocks.length + 1) f.entry {}

end ReactCompiler.Graph.Function
