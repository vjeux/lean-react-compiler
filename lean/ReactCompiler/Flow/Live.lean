import ReactCompiler.Flow.Search

/-!
# Which variables matter later

A variable matters at a point when some way from there reads it before it gets another value. The search leaves out the others: what is known of them is of no use, and it would differ
between the ways that come together.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

/-- The variables that an instruction reads. -/
def Action.reads {Op : Type} : Action Op → List Place
  | .load y | .store _ _ y => [y]
  | .declare _ _ => []
  | .op _ args _ _ => args

namespace Graph

variable {Op Ask : Type}

/-- The variables that an instruction writes. -/
def Instr.writes (i : Instr Op) : List Place := i.lvalue :: i.action.targets

/-- For each block: what matters at its beginning, after its phis. -/
abbrev Live := TreeMap Nat (TreeSet Nat)

namespace Function

/-- What matters on the way from one block to another. -/
def liveEdge (blocks : BlockMap Op Ask) (live : Live) (source target : Nat) : TreeSet Nat := match blocks[target]? with
  | none => {}
  | some b =>
    let inside := live.getD target {}
    b.phis.foldl (init := b.phis.foldl (fun s φ => s.erase φ.place.id) inside) fun s φ =>
      if inside.contains φ.place.id then match φ.operands.lookup source with
        | some y => s.insert y.id
        | none => s
      else s

/-- What matters when an instruction of the block throws. -/
def liveHandler (blocks : BlockMap Op Ask) (live : Live) (source : Nat) (last : Terminal Ask) : TreeSet Nat := match last.handler with
  | none => {}
  | some h =>
    let s := liveEdge blocks live source h.block
    match h.binding with
    | some x => s.erase x.id
    | none => s

/-- What matters before these instructions of a block and its end. -/
def liveBefore (blocks : BlockMap Op Ask) (live : Live) (id : Nat) (rest : List (Instr Op)) (last : Terminal Ask) : TreeSet Nat :=
  let caught := liveHandler blocks live id last
  let onward := last.nexts.foldl (fun s b => s.insertMany (liveEdge blocks live id b)) caught
  let after := last.operands.foldl (fun s x => s.insert x.id) onward
  rest.foldr (init := after) fun i s => ((i.writes.foldl (fun s x => s.erase x.id) s).insertMany caught).insertMany (i.action.reads.map Place.id)

/-- Goes through the blocks until nothing changes. -/
def liveLoop (f : Function Op Ask) (blocks : BlockMap Op Ask) : Nat → Live → Live
  | 0, live => live
  | n + 1, live =>
    let (changed, live) := f.blocks.foldr (init := (false, live)) fun b (changed, live) =>
      let s := liveBefore blocks live b.id b.instrs b.last
      if s.size == (live.getD b.id {}).size then (changed, live) else (true, live.insert b.id s)
    if changed then liveLoop f blocks n live else live

def live (f : Function Op Ask) : Live := f.liveLoop (blockMap f.blocks) (f.blocks.length * f.blocks.length + 2) {}

/-- What matters at a point. -/
def liveAt (blocks : BlockMap Op Ask) (live : Live) : Point Op Ask → TreeSet Nat
  | .block b rest last => liveBefore blocks live b rest last
  | .lost => {}

/-- All places in a graph. -/
def places (f : Function Op Ask) : List Place :=
  f.context ++ f.params.map (·.place) ++ f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.place :: φ.operands.map Prod.snd) ++ b.instrs.flatMap (fun i => i.writes ++ i.action.reads) ++ b.last.places

/-- How many instructions and blocks there are. -/
def size (f : Function Op Ask) : Nat := f.blocks.foldl (fun n b => n + b.instrs.length + 1) 1

end Function

/-- A point at the beginning of a block. -/
def Point.begins (lengths : TreeMap Nat Nat) : Point Op Ask → Bool
  | .block b rest _ => lengths[b]? == some rest.length
  | .lost => true

/-- What the search has to know of two graphs in which the same blocks have the same numbers. A block that only the second one has matters when several others go to it, and can begin anywhere in
the first one. `drops` says whether instructions can be missing in the second one. An instruction that is in both has the same variable for its result then. -/
def hints {Op' Ask' : Type} (drops : Bool) (f : Function Op Ask) (g : Function Op' Ask') : Hints (Point Op Ask) (Point Op' Ask') :=
  let lengths (blocks : List (Nat × Nat)) : TreeMap Nat Nat := TreeMap.ofList blocks
  let fl := lengths (f.blocks.map fun b => (b.id, b.instrs.length))
  let gl := lengths (g.blocks.map fun b => (b.id, b.instrs.length))
  let fb := blockMap f.blocks
  let gb := blockMap g.blocks
  let fv := f.live
  let gv := g.live
  let params := f.context.map Place.id ++ f.params.map (·.place.id)
  let ways : TreeMap Nat Nat := g.blocks.foldl (fun m b => b.last.successors.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m) {}
  { drops
    head := fun q => q.begins gl && match q with
      | .block b _ _ => fl.contains b || ways.getD b 0 > 1
      | .lost => true
    synced := fun p q => match q with
      | .block b _ _ => if fl.contains b then (match p with
          | .block b' _ _ => b' == b && p.begins fl
          | .lost => false) else true
      | .lost => true
    key := fun q => match q with
      | .block b _ _ => b
      | .lost => 0
    live := fun p q =>
      let s := Function.liveAt fb fv p
      let t := Function.liveAt gb gv q
      (s.contains, t.contains)
    unset := (f.live.getD f.entry {}).toList.filter (!params.contains ·)
    fuel := 2 * (f.size + g.size) + 10 }

end Graph

end ReactCompiler
