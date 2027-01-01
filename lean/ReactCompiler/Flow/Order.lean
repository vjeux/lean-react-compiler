import ReactCompiler.Flow.Graph
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# The order of the blocks

What several passes do after they have cut a way: blocks that no run comes to are left out, the others are brought in order again, and everything gets its number (`HIRBuilder.ts`). Nobody
has to trust it, since each pass has its result checked.
-/

namespace ReactCompiler.Graph

open Std (TreeMap TreeSet)

variable {Op Ask : Type}

/-- With other numbers for the blocks. -/
def Terminal.mapBlocks (g : Nat → Nat) : Terminal Ask → Terminal Ask
  | .unsupported => .unsupported
  | .unreachable => .unreachable
  | .throw x => .throw x
  | .return how x => .return how x
  | .goto why b => .goto why (g b)
  | .if ask x yes no f => .if ask x (g yes) (g no) (g f)
  | .branch ask x yes no f => .branch ask x (g yes) (g no) (g f)
  | .switch ask x cases f => .switch ask x (cases.map fun c => { c with block := g c.block }) (g f)
  | .doWhile loop test f => .doWhile (g loop) (g test) (g f)
  | .while test loop f => .while (g test) (g loop) (g f)
  | .for init test update loop f => .for (g init) (g test) (update.map g) (g loop) (g f)
  | .forOf init test loop f => .forOf (g init) (g test) (g loop) (g f)
  | .forIn init loop f => .forIn (g init) (g loop) (g f)
  | .logical test f => .logical (g test) (g f)
  | .ternary test f => .ternary (g test) (g f)
  | .optional o test f => .optional o (g test) (g f)
  | .label b f => .label (g b) (g f)
  | .sequence b f => .sequence (g b) (g f)
  | .maybeThrow b h => .maybeThrow (g b) (h.map fun h => { h with block := g h.block })
  | .try b x h f => .try (g b) x (g h) (g f)
  | .scope s b f => .scope s (g b) (g f)
  | .prunedScope s b f => .prunedScope s (g b) (g f)

/-- All variables that an instruction writes. -/
def Instr.writes (i : Instr Op) : List Place := i.lvalue :: i.action.targets

/-- The variables that a terminal reads, and the one that a `try` has for what is thrown. -/
def Terminal.variables (t : Terminal Ask) : List Place := t.operands ++ match t with
  | .try _ x _ _ => x.toList
  | _ => []

/-- All variables in it: those that it reads, and the one for what is thrown. -/
def Terminal.places (t : Terminal Ask) : List Place := t.operands ++ match t with
  | .try _ x _ _ => x.toList
  | .maybeThrow _ h => (h.bind Handler.binding).toList
  | _ => []

/-- With other variables where some are read. -/
def _root_.ReactCompiler.Action.mapReads (g : Place → Place) : Action Op → Action Op
  | .load y => .load (g y)
  | .store k x y => .store k x (g y)
  | .declare k x => .declare k x
  | .op o args k targets => .op o (args.map g) k targets

def _root_.ReactCompiler.Action.mapTargets (g : Place → Place) : Action Op → Action Op
  | .load y => .load y
  | .store k x y => .store k (g x) y
  | .declare k x => .declare k (g x)
  | .op o args k targets => .op o args k (targets.map g)

/-- With other variables where it reads some, and where it notes what was thrown. -/
def Terminal.mapPlaces (g : Place → Place) : Terminal Ask → Terminal Ask
  | .throw x => .throw (g x)
  | .return how x => .return how (g x)
  | .if ask x yes no f => .if ask (g x) yes no f
  | .branch ask x yes no f => .branch ask (g x) yes no f
  | .switch ask x cases f => .switch ask (g x) (cases.map fun c => { c with test := c.test.map g }) f
  | .maybeThrow b h => .maybeThrow b (h.map fun h => { h with binding := h.binding.map g })
  | .try b x h f => .try b (x.map g) h f
  | t => t

/-- All blocks that it names, also those that only say where something ends. -/
def Terminal.blocks : Terminal Ask → List Nat
  | .unsupported | .unreachable | .throw _ | .return _ _ => []
  | .goto _ b => [b]
  | .if _ _ yes no f | .branch _ _ yes no f => [yes, no, f]
  | .switch _ _ cases f => cases.map Case.block ++ [f]
  | .doWhile loop test f => [loop, test, f]
  | .while test loop f => [test, loop, f]
  | .for init test update loop f => [init, test] ++ update.toList ++ [loop, f]
  | .forOf init test loop f => [init, loop, test, f]
  | .forIn init loop f => [init, loop, f]
  | .logical test f | .ternary test f | .optional _ test f => [test, f]
  | .label b f | .sequence b f | .scope _ b f | .prunedScope _ b f => [b, f]
  | .maybeThrow b h => b :: (h.map Handler.block).toList
  | .try b _ h f => [b, h, f]

/-- The first number that no block has. -/
def Function.nextBlock (f : Function Op Ask) : Nat := f.blocks.foldl (init := 0) fun n b => b.last.blocks.foldl (fun n b => max n (b + 1)) (max n (b.id + 1))

/-- With another block after the whole statement. -/
def Terminal.withFallthrough (g : Nat → Nat) : Terminal Ask → Terminal Ask
  | .if ask x yes no f => .if ask x yes no (g f)
  | .branch ask x yes no f => .branch ask x yes no (g f)
  | .switch ask x cases f => .switch ask x cases (g f)
  | .doWhile loop test f => .doWhile loop test (g f)
  | .while test loop f => .while test loop (g f)
  | .for init test update loop f => .for init test update loop (g f)
  | .forOf init test loop f => .forOf init test loop (g f)
  | .forIn init loop f => .forIn init loop (g f)
  | .logical test f => .logical test (g f)
  | .ternary test f => .ternary test (g f)
  | .optional o test f => .optional o test (g f)
  | .label b f => .label b (g f)
  | .sequence b f => .sequence b (g f)
  | .try b x h f => .try b x h (g f)
  | .scope s b f => .scope s b (g f)
  | .prunedScope s b f => .prunedScope s b (g f)
  | t => t

abbrev BlockMap (Op Ask : Type) := TreeMap Nat (Block Op Ask)

def blockMap (blocks : List (Block Op Ask)) : BlockMap Op Ask := blocks.foldl (fun m b => m.insert b.id b) {}

/-- The number of the first thing that it does. -/
def Block.first (b : Block Op Ask) : Nat := (b.instrs.head?.map Instr.id).getD b.lastId

/-- Where the walk through the blocks has been. -/
structure Walk where
  visited : TreeSet Nat := {}
  used : TreeSet Nat := {}
  /-- The blocks after a statement that a run comes to. -/
  after : TreeSet Nat := {}
  order : List Nat := []

def walk (blocks : BlockMap Op Ask) : Nat → Nat → Bool → Walk → Walk
  | 0, _, _, w => w
  | n + 1, b, isUsed, w =>
    let wasUsed := w.used.contains b
    let wasVisited := w.visited.contains b
    let w := { w with visited := w.visited.insert b, used := if isUsed then w.used.insert b else w.used }
    if wasVisited && (wasUsed || !isUsed) then w
    else match blocks[b]? with
      | none => w
      | some block =>
        let w := match block.last.fallthrough with
          | some f => walk blocks n f false (if isUsed then { w with after := w.after.insert f } else w)
          | none => w
        let w := block.last.successors.reverse.foldl (fun w s => walk blocks n s isUsed w) w
        if wasVisited then w else { w with order := b :: w.order }

namespace Function

/-- Brings the blocks in the order of the source again, and leaves out those that no run comes to. The block after a statement stays, without its instructions, so that it's known where the
statement ends. -/
def reversePostorder (f : Function Op Ask) : Function Op Ask :=
  let blocks := blockMap f.blocks
  let w := walk blocks (2 * f.blocks.length + 2) f.entry true {}
  { f with blocks := w.order.filterMap fun b => do
      let block ← blocks[b]?
      if w.used.contains b then some block
      else if w.after.contains b then some { block with instrs := [], last := .unreachable }
      else none }

/-- The update of a loop that is never reached. -/
def removeUnreachableForUpdates (f : Function Op Ask) : Function Op Ask :=
  let ids := TreeSet.ofList (f.blocks.map Block.id)
  { f with blocks := f.blocks.map fun b => match b.last with
      | .for init test (some update) loop after => if ids.contains update then b else { b with last := .for init test none loop after }
      | _ => b }

/-- A `do … while` whose test is never reached is its body. -/
def removeDeadDoWhileStatements (f : Function Op Ask) : Function Op Ask :=
  let ids := TreeSet.ofList (f.blocks.map Block.id)
  { f with blocks := f.blocks.map fun b => match b.last with
      | .doWhile loop test _ => if ids.contains test then b else { b with last := .goto .break loop }
      | _ => b }

/-- A `try` in which nothing throws. -/
def removeUnnecessaryTryCatch (f : Function Op Ask) : Function Op Ask :=
  let ids := TreeSet.ofList (f.blocks.map Block.id)
  let preds : TreeMap Nat (List Nat) := f.blocks.foldl (fun m b => m.insert b.id b.preds) {}
  let (preds, dead, blocks) := f.blocks.foldl (init := (preds, ([] : List Nat), ([] : List (Block Op Ask)))) fun (preds, dead, out) b => match b.last with
    | .try block _ handler after =>
      if ids.contains handler then (preds, dead, b :: out)
      else
        let b := { b with last := .goto .break block }
        match preds[after]? with
        | some [p] => if p == handler then (preds, after :: dead, b :: out) else (preds, dead, b :: out)
        | some ps => (preds.insert after (ps.filter (· != handler)), dead, b :: out)
        | none => (preds, dead, b :: out)
    | _ => (preds, dead, b :: out)
  { f with blocks := blocks.reverse.filterMap fun b => if dead.contains b.id then none else some { b with preds := preds.getD b.id b.preds } }

/-- Numbers for the instructions and the terminals, in the order of the blocks. -/
def numberInstructions (f : Function Op Ask) : Function Op Ask :=
  let (_, blocks) := f.blocks.foldl (init := (0, ([] : List (Block Op Ask)))) fun (n, out) b =>
    let (n, instrs) := b.instrs.foldl (init := (n, ([] : List (Instr Op)))) fun (n, out) i => (n + 1, { i with id := n + 1 } :: out)
    (n + 1, { b with instrs := instrs.reverse, lastId := n + 1 } :: out)
  { f with blocks := blocks.reverse }

def markWalk (blocks : BlockMap Op Ask) : Nat → Nat → Option Nat → TreeSet Nat × TreeMap Nat (List Nat) → TreeSet Nat × TreeMap Nat (List Nat)
  | 0, _, _, w => w
  | n + 1, b, source, (visited, preds) => match blocks[b]? with
    | none => (visited, preds)
    | some block =>
      let preds := match source with
        | some p => let ps := preds.getD b []; if ps.contains p then preds else preds.insert b (ps ++ [p])
        | none => preds
      if visited.contains b then (visited, preds)
      else block.last.successors.foldl (fun w s => markWalk blocks n s (some b) w) (visited.insert b, preds)

/-- Notes for each block which ones go to it. -/
def markPredecessors (f : Function Op Ask) : Function Op Ask :=
  let (_, preds) := markWalk (blockMap f.blocks) (f.blocks.length + 2) f.entry none ({}, {})
  { f with blocks := f.blocks.map fun b => { b with preds := preds.getD b.id [] } }

/-- After a way was cut. -/
def cleanUp (f : Function Op Ask) : Function Op Ask := f.reversePostorder.removeUnreachableForUpdates.removeDeadDoWhileStatements.removeUnnecessaryTryCatch.numberInstructions

end Function

end ReactCompiler.Graph
