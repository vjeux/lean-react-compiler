import ReactCompiler.Flow.Checked
import Std.Data.TreeMap

/-!
# enterSSA

Every variable is written in one place only (`EnterSSA.ts`): each time a variable of the source gets a value, that is a new variable. Where ways come together that bring different ones, a phi
takes the one of the way that the run came on.

The variables that a nested function captures have the same numbers in it as outside of it. So the pass goes through a function and those within it at once.

One thing is different from the original: what a handler sees. When `({ a } = f())` throws, nothing was written, so the handler gets the `a` from before that instruction.
-/

namespace ReactCompiler

open Std (TreeMap)

namespace Graph

variable {Op Ask : Type}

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

end Graph

/-! ## Functions within functions -/

/-- A function with those that are written within it, each by its number. -/
abbrev Family (Fn Op Ask : Type) := List (Fn × Graph.Function Op Ask)

/-- Goes through a function and those within it, from the outside to the inside. `run` is told the variables that a function captures, as they are outside of it now. `nested` says which
function an instruction makes, and `n` is the first number that isn't used yet. -/
def Family.run {Fn Op Ask : Type} [DecidableEq Fn] (nested : Op → Option Fn) (run : Nat → List Place → Graph.Function Op Ask → Graph.Function Op Ask × Nat) (old : Family Fn Op Ask) :
    Nat → Fn → List Place → Family Fn Op Ask × Nat → Family Fn Op Ask × Nat
  | 0, _, _, done => done
  | fuel + 1, f, captured, (done, n) => match old.lookup f, done.lookup f with
    | some g, none =>
      let (g, n) := run n captured g
      g.blocks.foldl (init := ((f, g) :: done, n)) fun done b => b.instrs.foldl (init := done) fun done i => match i.action with
        | .op o args _ _ => match nested o with
          | some h => Family.run nested run old fuel h args done
          | none => done
        | _ => done
    | _, _ => (done, n)

/-- The first number that no variable has. -/
def Family.next {Fn Op Ask : Type} (fs : Family Fn Op Ask) : Nat := fs.foldl (init := 0) fun n (_, f) => f.places.foldl (fun n x => max n (x.id + 1)) (max n (f.returns.id + 1))

namespace EnterSSA

open Graph

variable {Op Ask : Type}

/-- New numbers by the old ones. -/
abbrev Names := TreeMap Nat Nat

structure State where
  /-- The first number that isn't used yet. -/
  next : Nat
  /-- For each block: what its variables are at the beginning, as far as somebody asked. -/
  starts : TreeMap Nat Names := {}
  /-- What it has written. -/
  writes : TreeMap Nat Names := {}
  /-- What it had written before its first instruction that can throw. -/
  throws : TreeMap Nat Names := {}
  /-- How many of the blocks that go to it weren't seen yet, and the variables for which that has to be known. -/
  unseen : TreeMap Nat Nat := {}
  waiting : TreeMap Nat (List (Place × Nat)) := {}
  phis : TreeMap Nat (List Phi) := {}

abbrev M := StateM State

def fresh : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

def setStart (b old new : Nat) : M Unit := modify fun s => { s with starts := s.starts.insert b ((s.starts.getD b {}).insert old new) }

mutual

/-- What the variable is at the beginning of a block. One that nobody has written keeps its number. -/
def start (blocks : BlockMap Op Ask) : Nat → Nat → Place → M Nat
  | 0, _, x => return x.id
  | n + 1, b, x => do
    let s ← get
    if let some y := (s.starts.getD b {})[x.id]? then return y
    match (blocks[b]?).elim [] Block.preds with
    | [] => return x.id
    | preds =>
      if 0 < s.unseen.getD b 0 then
        let y ← fresh
        modify fun s => { s with waiting := s.waiting.insert b (s.waiting.getD b [] ++ [(x, y)]) }
        setStart b x.id y
        return y
      else match preds with
        | [p] =>
          let y ← edge blocks n p b x
          setStart b x.id y
          return y
        | _ =>
          -- This comes first, since the way back from a loop asks for it again.
          let y ← fresh
          setStart b x.id y
          addPhi blocks n b preds x y
          return y

/-- What it is on the way from one block to another. -/
def edge (blocks : BlockMap Op Ask) : Nat → Nat → Nat → Place → M Nat
  | 0, _, _, x => return x.id
  | n + 1, p, b, x => do
    let s ← get
    let last := (blocks[p]?).map Block.last
    let isHandler := ((last.bind Terminal.handler).map Handler.block) == some b && !((last.elim [] Terminal.nexts).contains b)
    let written := match isHandler, s.throws[p]? with
      | true, some before => before
      | _, _ => s.writes.getD p {}
    match written[x.id]? with
    | some y => return y
    | none => start blocks n p x

def addPhi (blocks : BlockMap Op Ask) : Nat → Nat → List Nat → Place → Nat → M Unit
  | 0, _, _, _, _ => return
  | n + 1, b, preds, x, y => do
    let operands ← edges blocks n b preds x
    modify fun s => { s with phis := s.phis.insert b (s.phis.getD b [] ++ [{ place := { x with id := y }, operands }]) }

def edges (blocks : BlockMap Op Ask) : Nat → Nat → List Nat → Place → M (List (Nat × Place))
  | 0, _, _, _ => return []
  | _, _, [], _ => return []
  | n + 1, b, p :: preds, x => do
    let y ← edge blocks (n + 1) p b x
    return (p, { x with id := y }) :: (← edges blocks n b preds x)

end

section
variable (blocks : BlockMap Op Ask) (fuel : Nat)

/-- A variable that the block reads now. -/
def use (b : Nat) (x : Place) : M Place := do
  match ((← get).writes.getD b {})[x.id]? with
  | some y => return { x with id := y }
  | none => return { x with id := ← start blocks fuel b x }

def define (b : Nat) (x : Place) : M Place := do
  let y ← fresh
  modify fun s => { s with writes := s.writes.insert b ((s.writes.getD b {}).insert x.id y) }
  return { x with id := y }

def instr (b : Nat) (i : Instr Op) : M (Instr Op) := do
  let action ← match i.action with
    | .load y => return { i with action := .load (← use blocks fuel b y), lvalue := ← define b i.lvalue }
    | .store k x y =>
      let y ← use blocks fuel b y
      pure (.store k (← define b x) y)
    | .declare k x => pure (.declare k (← define b x))
    | .op o args k targets =>
      let args ← args.mapM (use blocks fuel b)
      modify fun s => if s.throws.contains b then s else { s with throws := s.throws.insert b (s.writes.getD b {}) }
      pure (.op o args k (← targets.mapM (define b)))
  return { i with action, lvalue := ← define b i.lvalue }

def terminal (b : Nat) (t : Terminal Ask) : M (Terminal Ask) := do
  let places := t.places
  let new ← places.mapM (use blocks fuel b)
  let names : Names := (places.zip new).foldl (fun m (x, y) => m.insert x.id y.id) {}
  return t.mapPlaces fun x => { x with id := names.getD x.id x.id }

/-- Another way into a block is seen. When it was the last one, the phis that waited for it are made. -/
def seen (visited : Std.TreeSet Nat) (b : Nat) : M Unit := do
  let preds := (blocks[b]?).elim [] Block.preds
  let left := ((← get).unseen.getD b preds.length) - 1
  modify fun s => { s with unseen := s.unseen.insert b left }
  if left == 0 && visited.contains b then
    for (x, y) in (← get).waiting.getD b [] do addPhi blocks fuel b preds x y

end

/-- One function. `captured` are the variables that it captures, as they are outside of it. -/
def function (next : Nat) (captured : List Place) (f : Function Op Ask) : Function Op Ask × Nat :=
  let blocks := blockMap f.blocks
  let fuel := 4 * f.blocks.length + 4
  let go : M (Function Op Ask) := do
    modify fun s => { s with unseen := f.blocks.foldl (fun m b => m.insert b.id b.preds.length) {} }
    -- They have their new numbers already.
    for (x, y) in f.context.zip captured do modify fun s => { s with writes := s.writes.insert f.entry ((s.writes.getD f.entry {}).insert x.id y.id) }
    let context := f.context.zipWith (fun x y => { x with id := y.id }) captured
    let params ← f.params.mapM fun p => do return { p with place := ← define f.entry p.place }
    let mut done := []
    let mut visited : Std.TreeSet Nat := {}
    for b in f.blocks do
      visited := visited.insert b.id
      let instrs ← b.instrs.mapM (instr blocks fuel b.id)
      let last ← terminal blocks fuel b.id b.last
      done := { b with instrs, last } :: done
      for next in b.last.successors do seen blocks fuel visited next
    let s ← get
    return { f with context, params, blocks := done.reverse.map fun b => { b with phis := s.phis.getD b.id [] } }
  let (f, s) := go.run { next }
  (f, s.next)

end EnterSSA

/-- A function and those within it, without the check. -/
def Family.enterSSA {Fn Op Ask : Type} [DecidableEq Fn] (nested : Op → Option Fn) (fs : Family Fn Op Ask) : Family Fn Op Ask := match fs with
  | [] => []
  | (main, f) :: _ => (Family.run nested EnterSSA.function fs fs.length main f.context ([], fs.next)).1

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] [DecidableEq M.Fn]

/-- A function of the source with those within it, `members`, of which it is the first one. -/
def enterSSA (N : Known M) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) : Program (Graph.form M) :=
  Graph.checkedFamily N false P (Family.enterSSA nested (members.map fun f => (f, P f)))

/-- spec 002 FR1 -/
theorem EnterSSA.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) :
    Correct mem L P (enterSSA N nested members P) := Graph.checkedFamily_correct false hN P _

end

end ReactCompiler
