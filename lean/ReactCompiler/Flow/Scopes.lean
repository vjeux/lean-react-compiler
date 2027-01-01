import ReactCompiler.Flow.Order

/-!
# Which instructions are to be remembered

The passes that decide put variables whose values are made together into a *scope*, with the range of instructions that makes them. Until `buildReactiveScopeTerminalsHIR` a scope is only
that: numbers beside the graph. The passes here bring the ranges into a form in which they can be blocks. A scope begins and ends in the same statement. Of two scopes one is within the other
one, or they have nothing in common. And what has to be written together is in the same scope.

They say what to try, and nobody has to trust them. Whether a block can be skipped is checked when all is done (`ReactCompiler.Blocks`).
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

/-- From one instruction up to another one, which is no part of it any more. -/
structure Range where
  first : Nat
  stop : Nat
deriving DecidableEq, Repr, Inhabited

namespace Range

def has (r : Range) (n : Nat) : Bool := r.first ≤ n && n < r.stop

/-- The smallest one that has both. -/
def join (r s : Range) : Range := ⟨min r.first s.first, max r.stop s.stop⟩

end Range

/-- The scopes of one function. Variables and scopes are numbers. -/
structure Scopes where
  /-- The scope of a variable. -/
  of : TreeMap Nat Nat := {}
  /-- The scope that it was put into at first. Its value can change as long as that one goes (`mutableRange`). -/
  origin : TreeMap Nat Nat := {}
  ranges : TreeMap Nat Range := {}
deriving Inhabited

/-- Scopes that become one: each with the one that stands for all. -/
abbrev Groups := TreeMap Nat Nat

/-- Puts these into one group, and with them all that they are in a group with already. What stands for the first one stands for all then. -/
def Groups.join (g : Groups) : List Nat → Groups
  | [] => g
  | c :: cs =>
    let root := g.getD c c
    let old := cs.map fun c => g.getD c c
    (c :: cs).foldl (fun g c => g.insert c root) (g.map fun _ r => if old.contains r then root else r)

namespace Scopes

variable {Op Ask : Type}

/-- The scope of a variable, if it goes on at the instruction `n`. -/
def at? (s : Scopes) (n x : Nat) : Option Nat := do
  let c ← s.of[x]?
  let r ← s.ranges[c]?
  if r.has n then some c else none

/-- Whether its value can still change at the instruction `n`. -/
def changes (s : Scopes) (n x : Nat) : Bool := match s.origin[x]?.bind (s.ranges[·]?) with
  | some r => r.has n
  | none => false

/-- The scope that stands for a group gets the range of all. -/
def join (s : Scopes) (g : Groups) : Scopes := { s with ranges := g.foldl (init := s.ranges) fun m c root => match m[c]?, m[root]? with
  | some r, some r' => m.insert root (r'.join r)
  | _, _ => m }

/-- The scopes that a function has, in the order in which one meets them (`getScopes`). -/
def list (s : Scopes) (f : Graph.Function Op Ask) : List (Scope Ask) :=
  let xs := f.blocks.flatMap fun b => b.instrs.flatMap (fun i => i.writes ++ i.action.reads) ++ b.last.variables
  let (_, cs) := xs.foldl (init := (({} : TreeSet Nat), ([] : List (Scope Ask)))) fun (seen, out) x => match s.of[x.id]? with
    | some c => if seen.contains c then (seen, out) else (seen.insert c, match s.ranges[c]? with
      | some r => if r.first = r.stop then out else { id := c, first := r.first, stop := r.stop } :: out
      | none => out)
    | none => (seen, out)
  cs.reverse

/-- The ranges when the scopes are a part of the graph, where the instructions have other numbers. -/
def renumbered (s : Scopes) (f : Graph.Function Op Ask) : Scopes := { s with ranges := f.blocks.foldl (init := s.ranges) fun m b => match b.last with
  | .scope c _ _ | .prunedScope c _ _ => m.insert c.id ⟨c.first, c.stop⟩
  | _ => m }

/-! ## What is written together -/

/-- `alignMethodCallScopes`: in `a.b(c)` the call and what gets `a.b` are in the same scope, or both in none. `isCall` says which instructions have the object and its method as their first two
arguments. -/
def alignMethodCallScopes (isCall : Op → Bool) (f : Graph.Function Op Ask) (s : Scopes) : Scopes :=
  let calls := f.blocks.flatMap fun b => b.instrs.filterMap fun i => match i.action with
    | .op o (_ :: method :: _) _ _ => if isCall o then some (i.lvalue.id, method.id) else none
    | _ => none
  let (moved, groups) := calls.foldl (init := (({} : TreeMap Nat (Option Nat)), ({} : Groups))) fun (moved, groups) (x, method) => match s.of[x]?, s.of[method]? with
    | some c, some d => (moved, groups.join [c, d])
    | none, none => (moved, groups)
    | c, _ => (moved.insert method c, groups)
  let one (of : TreeMap Nat Nat) (i : Graph.Instr Op) : TreeMap Nat Nat :=
    let x := i.lvalue.id
    match moved[x]?, of[x]? with
    | some (some c), _ => of.insert x c
    | some none, _ => of.erase x
    | none, some c => of.insert x (groups.getD c c)
    | none, none => of
  { s.join groups with of := f.blocks.foldl (fun of b => b.instrs.foldl one of) s.of }

/-- `alignObjectMethodScopes`: in `{ a() { … } }` the method and the object are in the same scope, since they can only be written together. -/
def alignObjectMethodScopes (isMethod isObject : Op → Bool) (f : Graph.Function Op Ask) (s : Scopes) : Except String Scopes := do
  let is := f.blocks.flatMap Graph.Block.instrs
  let methods := is.foldl (init := ({} : TreeSet Nat)) fun ms i => match i.action with
    | .op o _ _ _ => if isMethod o then ms.insert i.lvalue.id else ms
    | _ => ms
  let groups ← is.foldlM (init := ({} : Groups)) fun groups i => match i.action with
    | .op o xs _ _ => if isObject o then (xs.filter fun x => methods.contains x.id).foldlM (init := groups) fun groups x => match s.of[x.id]?, s.of[i.lvalue.id]? with
        | some c, some d => return groups.join [c, d]
        | _, _ => throw s!"the object of instruction {i.id} or a method of it is in no scope"
      else return groups
    | _ => return groups
  return { s.join groups with of := is.foldl (init := s.of) fun of i => match of[i.lvalue.id]? with
    | some c => of.insert i.lvalue.id (groups.getD c c)
    | none => of }

/-! ## Within one statement -/

namespace Align

structure State where
  ranges : TreeMap Nat Range
  /-- The scopes that go on. -/
  active : TreeSet Nat := {}
  seen : TreeSet Nat := {}
  /-- The statements around this place, the innermost one first: the block after each one, and its instructions. -/
  around : List (Nat × Range) := []
  /-- For a block that is a part of an expression: the instructions of the whole statement. -/
  within : TreeMap Nat Range := {}

def State.change (s : State) (p : Range → Bool) (g : Range → Range) : State :=
  { s with ranges := s.active.foldl (init := s.ranges) fun m c => match m[c]? with
      | some r => if p r then m.insert c (g r) else m
      | none => m }

/-- A variable is used at the instruction `n`. -/
def State.use (all : Scopes) (n : Nat) (within : Option Range) (s : State) (x : Place) : State := match ({ all with ranges := s.ranges }).at? n x.id with
  | none => s
  | some c =>
    let isNew := !s.seen.contains c
    let s := { s with active := s.active.insert c, seen := s.seen.insert c }
    match within with
    | some r => if isNew then { s with ranges := s.ranges.modify c r.join } else s
    | none => s

def State.block (all : Scopes) (blocks : Graph.BlockMap Op Ask) (s : State) (b : Graph.Block Op Ask) : Except String State := do
  let first (id : Nat) : Except String Nat := match blocks[id]? with
    | some b => .ok b.first
    | none => .error s!"there is no block {id}"
  let s := { s with active := s.active.filter fun c => b.first < (s.ranges.getD c ⟨0, 0⟩).stop }
  let s := match s.around with
    | (after, r) :: around => if after = b.id then { s with around }.change (fun _ => true) fun c => { c with first := min c.first r.first } else s
    | [] => s
  let within := s.within[b.id]?
  let s := b.instrs.foldl (fun s i => (i.writes ++ i.action.reads).foldl (State.use all i.id within) s) s
  let s := b.last.variables.foldl (State.use all b.lastId within) s
  let plain := match b.last with
    | .branch .. => none
    | t => t.fallthrough
  let s ← match plain, b.last with
    | some after, _ =>
      let stop ← first after
      if s.within.contains after then throw s!"two statements end at the block {after}"
      let s := s.change (b.lastId < ·.stop) fun r => { r with stop := max r.stop stop }
      pure { s with around := (after, ⟨b.lastId, stop⟩) :: s.around, within := match within with
        | some r => s.within.insert after r
        | none => s.within }
    | none, .goto _ target =>
      -- out of a statement that isn't the innermost one: who goes on here has to have all of it
      match s.around.tail.find? (·.1 = target) with
      | some (_, r) =>
        let stop ← first target
        pure (s.change (b.lastId < ·.stop) (·.join ⟨r.first, stop⟩))
      | none => pure s
    | none, _ => pure s
  b.last.blocks.foldlM (init := s) fun s next => do
    if s.within.contains next then return s
    match blocks[next]? with
    | none => throw s!"there is no block {next}"
    | some n =>
      if n.kind matches .block | .catch then return s
      match within, b.last.fallthrough with
      | some r, _ => return { s with within := s.within.insert next r }
      | none, some after => return { s with within := s.within.insert next ⟨b.lastId, ← first after⟩ }
      | none, none => throw s!"the block {b.id} goes into an expression that has no end"

end Align

/-- `alignReactiveScopesToBlockScopesHIR`: a scope ends in the same statement in which it began. -/
def alignReactiveScopesToBlockScopesHIR (f : Graph.Function Op Ask) (s : Scopes) : Except String Scopes := do
  let t ← f.blocks.foldlM (Align.State.block s (Graph.blockMap f.blocks)) { ranges := s.ranges }
  return { s with ranges := t.ranges }

/-! ## One within the other -/

namespace Overlap

structure State where
  /-- The scopes that begin and that end at an instruction, by its number. -/
  starts : List (Nat × List Nat)
  ends : List (Nat × List Nat)
  /-- Those that go on, in the order in which they began. -/
  active : List Nat := []
  groups : Groups := {}

/-- All that began after `c` and go on become one with it. -/
def State.close (s : State) (c : Nat) : State := match s.active.dropWhile (· != c) with
  | _ :: d :: ds => { s with groups := s.groups.join (c :: d :: ds) }
  | _ => s

/-- Comes to the instruction `n`. -/
def State.go (ranges : TreeMap Nat Range) (s : State) (n : Nat) : State :=
  let range (c : Nat) : Range := ranges.getD c ⟨0, 0⟩
  let s := match s.ends with
    | (m, cs) :: ends => if m ≤ n then
        (cs.mergeSort fun c d => (range d).first ≤ (range c).first).foldl (init := { s with ends }) fun (s : State) c => { s.close c with active := s.active.erase c }
      else s
    | [] => s
  match s.starts with
  | (m, cs) :: starts => if m ≤ n then
      let cs := cs.mergeSort fun c d => (range d).stop ≤ (range c).stop
      -- two with the same instructions are the same block
      let groups := (cs.zip cs.tail).foldl (init := s.groups) fun (g : Groups) (c, d) => if (range c).stop = (range d).stop then g.join [c, d] else g
      { s with starts, active := s.active ++ cs, groups }
    else s
  | [] => s

/-- An instruction that changes a value of an outer scope can't be in an inner one. -/
def State.use (all : Scopes) (n : Nat) (s : State) (x : Place) : State := match all.at? n x.id with
  | some c => if all.changes n x.id then s.close c else s
  | none => s

end Overlap

/-- `mergeOverlappingReactiveScopesHIR`: of two scopes one is within the other one, or they have nothing in common. `skips` says that a function captures this variable and can't change its
value, by its type. -/
def mergeOverlappingReactiveScopesHIR (skips : Op → Place → Bool) (f : Graph.Function Op Ask) (s : Scopes) : Scopes :=
  let cs := s.list f
  let add (m : TreeMap Nat (List Nat)) (n c : Nat) := m.insert n (m.getD n [] ++ [c])
  let starts := cs.foldl (fun m c => add m c.first c.id) ({} : TreeMap Nat (List Nat))
  let ends := cs.foldl (fun m c => add m c.stop c.id) ({} : TreeMap Nat (List Nat))
  let t := f.blocks.foldl (init := ({ starts := starts.toList, ends := ends.toList } : Overlap.State)) fun t b =>
    let t := b.instrs.foldl (init := t) fun t i =>
      let t := t.go s.ranges i.id
      let reads := match i.action with
        | .op o xs _ _ => xs.filter fun x => !skips o x
        | a => a.reads
      (reads ++ i.writes).foldl (Overlap.State.use s i.id) t
    b.last.variables.foldl (Overlap.State.use s b.lastId) (t.go s.ranges b.lastId)
  { s.join t.groups with of := s.of.map fun _ c => t.groups.getD c c }

end Scopes

end ReactCompiler
