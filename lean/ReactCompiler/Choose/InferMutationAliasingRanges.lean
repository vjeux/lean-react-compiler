import ReactCompiler.Choose.InferMutationAliasingEffects

/-!
# inferMutationAliasingRanges

Until when each value can change (`InferMutationAliasingRanges.ts`). The effects of all instructions are a graph of values: which one is the same as another one, or is in it. Who changes a
value changes all that it is, and for a deep change also all that is in it. So each change goes along these arrows, and every value that it comes to can change until then.

For a function within another one that also says what a call of it does: which of the values that it captures or gets it changes, and which ones it puts into others.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)

namespace Ranges

inductive Made where
  | object | phi | function (f : Nat)
deriving DecidableEq

inductive Arrow where
  | alias | maybeAlias | capture
deriving DecidableEq

structure Node where
  made : Made
  /-- Where its value comes from, each with the time at which that was. -/
  createdFrom : List (Nat × Nat) := []
  captures : List (Nat × Nat) := []
  aliases : List (Nat × Nat) := []
  maybeAliases : List (Nat × Nat) := []
  /-- Where it goes, the last one first. -/
  arrows : List (Nat × Nat × Arrow) := []
  /-- How it was changed: whether it was for sure, and where. -/
  deep : Option (Bool × Loc) := none
  itself : Option (Bool × Loc) := none
  lastChanged : Nat := 0
  assignsCurrent : Option Bool := none

structure State where
  nodes : TreeMap Nat Node := {}
  /-- The first and the last instruction at which a value can change. 0 is for one that isn't known yet. -/
  ranges : TreeMap Nat Range := {}

def State.range (s : State) (x : Nat) : Range := s.ranges.getD x ⟨0, 0⟩

def State.make (s : State) (x : Place) (made : Made := .object) : State := { s with nodes := s.nodes.insert x.id { made } }

def State.link (s : State) (time : Nat) (how : Arrow) (isNew : Bool) (x y : Place) : State := match s.nodes[x.id]?, s.nodes[y.id]? with
  | some a, some _ =>
    let nodes := s.nodes.insert x.id { a with arrows := (time, y.id, how) :: a.arrows }
    let add (m : List (Nat × Nat)) := if m.any (·.1 = x.id) then m else m ++ [(x.id, time)]
    { s with nodes := nodes.modify y.id fun b =>
        if isNew then { b with createdFrom := add b.createdFrom } else match how with
          | .alias => { b with aliases := add b.aliases }
          | .maybeAlias => { b with maybeAliases := add b.maybeAliases }
          | .capture => { b with captures := add b.captures } }
  | _, _ => s

/-- Where a change goes on: the value, whether the change is deep, whether it came against the arrows, and whether it's for sure. -/
structure Going where
  x : Nat
  deep : Bool
  back : Bool
  sure : Bool

/-- A change at `time`. `stop` is the instruction after it, and there is none when it's only to see what it comes to. -/
partial def State.change (time : Nat) (stop : Option Nat) (loc : Loc) (assignsCurrent : Option Bool) (s : State) : List Going → TreeMap Nat Bool → State
  | [], _ => s
  | g :: rest, seen =>
    if (seen[g.x]?).any fun sure => sure || !g.sure then change time stop loc assignsCurrent s rest seen
    else
      let seen := seen.insert g.x g.sure
      match s.nodes[g.x]? with
      | none => change time stop loc assignsCurrent s rest seen
      | some n =>
        let note (old : Option (Bool × Loc)) : Option (Bool × Loc) := match old with
          | none => some (g.sure, loc)
          | some (sure, _) => if !sure && g.sure then some (g.sure, loc) else old
        let m := { n with
          assignsCurrent := n.assignsCurrent <|> assignsCurrent, lastChanged := max n.lastChanged time, deep := if g.deep then note n.deep else n.deep, itself := if g.deep then n.itself else note n.itself }
        let s := { s with nodes := s.nodes.insert g.x m, ranges := match stop with
          | some e => let r := s.range g.x; s.ranges.insert g.x { r with stop := max r.stop e }
          | none => s.ranges }
        let before (xs : List (Nat × Nat)) (deep sure : Bool) : List Going := (xs.filter (·.2 < time)).map fun (x, _) => { x, deep, back := true, sure }
        -- the last one goes on first
        let next := ((n.arrows.reverse.takeWhile (·.1 < time)).map fun (_, x, how) => { x, deep := g.deep, back := false, sure := g.sure && how != .maybeAlias : Going }) ++ before n.createdFrom true g.sure ++
          (if g.back || n.made != .phi then before n.aliases g.deep g.sure ++ before n.maybeAliases g.deep false else []) ++ (if g.deep then before n.captures true g.sure else [])
        change time stop loc assignsCurrent s (next.reverse ++ rest) seen

/-- A change that an instruction makes, until all others are known, too. -/
structure Pending where
  time : Nat
  id : Nat
  deep : Bool
  sure : Bool
  x : Place
  assignsCurrent : Option Bool := none

end Ranges

open Ranges in
/-- The same function with the effect of each place, until when each of its values can change, and what a call of it does. -/
def inferMutationAliasingRanges {Op Ask : Type} (C : Context Op Ask) (types : Types) (inners : Inners Op Ask) (isInner : Bool) (effects : Doings) (ranges : TreeMap Nat Range) (f : Graph.Function Op Ask) :
    Except String (Graph.Function Op Ask × TreeMap Nat Range × List Fx) := do
  let mut s : State := { ranges }
  let mut time := 0
  let mut calls : List Fx := []
  let mut changes : List Pending := []
  let mut later : TreeMap Nat (List (Nat × Place × Place)) := {}
  let mut seen : TreeSet Nat := {}
  let params := f.params.map (·.place)
  for x in params ++ f.context ++ [f.returns] do s := s.make x
  -- the graph
  for b in f.blocks do
    for φ in b.phis do
      s := s.make φ.place .phi
      for (p, x) in φ.operands do
        if seen.contains p then s := s.link time .alias false x φ.place else later := later.insert p (later.getD p [] ++ [(time, x, φ.place)])
        time := time + 1
    seen := seen.insert b.id
    for i in b.instrs do
      for e in effects.get i do
        match e with
        | .create x _ _ => s := s.make x
        | .createFunction _ g x => s := s.make x (.function g)
        | .createFrom x y =>
          s := (s.make y).link time .alias true x y
          time := time + 1
        | .assign x y =>
          if !s.nodes.contains y.id then s := s.make y
          s := s.link time .alias false x y
          time := time + 1
        | .alias x y =>
          s := s.link time .alias false x y
          time := time + 1
        | .maybeAlias x y =>
          s := s.link time .maybeAlias false x y
          time := time + 1
        | .capture x y =>
          s := s.link time .capture false x y
          time := time + 1
        | .mutate how conditionally x assignsCurrent =>
          changes := { time, id := i.id, deep := how = .transitive, sure := !conditionally, x, assignsCurrent := if assignsCurrent then some true else none } :: changes
          time := time + 1
        | .mutateFrozen .. | .mutateGlobal .. | .impure .. => calls := calls ++ [e]
        | .render _ =>
          calls := calls ++ [e]
          time := time + 1
        | .immutableCapture .. | .freeze .. | .apply .. => pure ()
    if let .try _ (some x) .. := b.last then if !s.nodes.contains x.id then s := s.make x
    for (t, x, y) in later.getD b.id [] do s := s.link t .alias false x y
    if let .return _ x := b.last then
      s := s.link time .alias false x f.returns
      time := time + 1
    for e in effects.last b do
      if let .alias x y := e then
        s := s.link time .alias false x y
        time := time + 1
  -- the changes
  for c in changes.reverse do
    s := s.change c.time (some (c.id + 1)) c.x.loc c.assignsCurrent [{ x := c.x.id, deep := c.deep, back := true, sure := c.sure }] {}
  let mut captured : TreeSet Nat := {}
  for x in f.context ++ params do
    let some n := s.nodes[x.id]? | continue
    for (how, c) in [(Change.plain, n.itself), (.transitive, n.deep)] do
      if let some (sure, loc) := c then
        calls := calls ++ [.mutate how (!sure) { x with loc } (how = .plain && sure && n.assignsCurrent.isSome)]
        captured := captured.insert x.id
  -- what happens to each place, with the ranges as they come out
  let mut r := s.ranges
  let mut blocks := []
  for b in f.blocks do
    let mut phis := []
    for φ in b.phis do
      let own := r.getD φ.place.id ⟨0, 0⟩
      let changesLater := b.first < own.stop
      if changesLater && own.first = 0 then r := r.insert φ.place.id { own with first := b.first - 1 }
      phis := { place := { φ.place with effect := .store }, operands := φ.operands.map fun (p, x) => (p, { x with effect := if changesLater then .capture else .read }) } :: phis
    let mut instrs := []
    for i in b.instrs do
      for x in writes C i do
        let own := r.getD x.id ⟨0, 0⟩
        r := r.insert x.id ⟨if own.first = 0 then i.id else own.first, if own.stop = 0 then i.id + 1 else own.stop⟩
      let now := r
      let uses : TreeMap Nat Effect := (effects.get i).foldl (init := {}) fun m e => match e with
        | .assign x y | .alias x y | .capture x y | .createFrom x y | .maybeAlias x y => (m.insert x.id (if i.id < (now.getD y.id ⟨0, 0⟩).stop then .capture else .read)).insert y.id .store
        | .mutate .plain false x _ => m.insert x.id .store
        | .mutate _ _ x _ => m.insert x.id .mutateMaybe
        | .freeze x _ again => if again then m else m.insert x.id .freeze
        | _ => m
      let write (x : Place) : Place := { x with effect := uses.getD x.id .mutateMaybe }
      let targets := (writes C i).map Place.id
      let read (x : Place) : Place := { x with effect := uses.getD x.id (if targets.contains x.id && !(C.look i matches .storeContext ..) then .mutateMaybe else .read) }
      for x in reads C inners i do
        let own := r.getD x.id ⟨0, 0⟩
        if i.id < own.stop && own.first = 0 then r := r.insert x.id { own with first := i.id }
      -- a function that is used before its declaration is made together with its variable
      if let .storeContext _ _ y := C.look i then
        let own := r.getD y.id ⟨0, 0⟩
        if own.stop ≤ i.id then r := r.insert y.id { own with stop := i.id + 1 }
      instrs := { i with lvalue := write i.lvalue, action := match i.action with
        | .load x => .load (read x)
        | .store k x y => .store k (write x) (read y)
        | .declare k x => .declare k (write x)
        | .op o xs k ys => .op o (xs.map read) k (ys.map write) } :: instrs
    if let .try _ (some x) .. := b.last then
      let own := r.getD x.id ⟨0, 0⟩
      if own.first = 0 then r := r.insert x.id ⟨b.lastId, if own.stop = 0 then b.lastId + 1 else own.stop⟩
    let last := b.last.mapPlaces fun x => { x with effect := if b.last matches .return .. then (if isInner then .read else .freeze) else .read }
    blocks := { b with phis := phis.reverse, instrs := instrs.reverse, last } :: blocks
  -- what a call gives, and what it puts into what
  calls := calls ++ [.create f.returns (if types.isPrimitive f.returns then .primitive else if types.isJsx f.returns then .frozen else .mutable) .knownReturnSignature]
  let tracked := params ++ f.context ++ [f.returns]
  for into in tracked do
    s := s.change time none into.loc none [{ x := into.id, deep := true, back := true, sure := false }] {}
    for x in tracked do
      if x.id = into.id || x.id = f.returns.id then continue
      if (s.nodes[x.id]?).any (·.lastChanged = time) then calls := calls ++ [if into.id = f.returns.id then .alias x into else .capture x into]
    time := time + 1
  let context := f.context.map fun x => if captured.contains x.id then { x with effect := .capture } else x
  return ({ f with context, blocks := blocks.reverse, params := f.params.map fun p => if captured.contains p.place.id then { p with place := { p.place with effect := .capture } } else p }, r, calls)

end ReactCompiler.Choose
