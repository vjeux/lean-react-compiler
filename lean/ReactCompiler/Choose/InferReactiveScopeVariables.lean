import ReactCompiler.Choose.InferMutationAliasingEffects

/-!
# inferReactiveScopeVariables

Which values are made together, and by which instructions (`InferReactiveScopeVariables.ts`). Each instruction that makes something, or changes something, puts that and all that it can change
then into one group. A group is a scope, which goes from the first instruction at which one of its values is there to the last one that can change one.
-/

namespace ReactCompiler.Choose

open Std (TreeMap)

/-- Variables in groups. -/
structure Together where
  /-- What stands for the group of each one. -/
  root : TreeMap Nat Nat := {}
  members : TreeMap Nat (List Nat) := {}
  /-- In the order in which they came in. -/
  order : Array Nat := #[]

/-- What stands for its group. A variable in none stands for itself. -/
def Together.of (t : Together) (x : Nat) : Nat := t.root.getD x x

def Together.join (t : Together) (xs : List Nat) : Together :=
  let t := xs.foldl (init := t) fun t x => if t.root.contains x then t else { root := t.root.insert x x, members := t.members.insert x [x], order := t.order.push x }
  match xs with
  | [] => t
  | x :: xs => (xs.foldl (init := (t, t.of x)) fun (t, r) y =>
      let q := t.of y
      if q = r then (t, r)
      else
        let (a, b) := (t.members.getD r [], t.members.getD q [])
        -- the smaller one goes into the other one
        let (r, q, a, b) := if a.length < b.length then (q, r, b, a) else (r, q, a, b)
        ({ t with root := b.foldl (fun m z => m.insert z r) t.root, members := (t.members.insert r (b ++ a)).erase q }, r)).1

/-- It can make a new object each time. -/
def Look.makes (types : Types) (lvalue : Place) : Look → Bool
  | .pattern _ _ parts _ => parts.any (· matches .rest _)
  | .taggedTemplate _ | .call .. | .callMethod .. => !types.isPrimitive lvalue
  | .regExp | .storeProperty .. | .storeElement .. | .array _ | .jsx .. | .jsxFragment .. | .new .. | .object .. | .extend .. | .unsupported | .objectMethod _ | .function _ => true
  | _ => false

/-- The variables that go together (`findDisjointMutableValues`). `ranges` says until when each can change. -/
def together {Op Ask : Type} (C : Context Op Ask) (types : Types) (inners : Inners Op Ask) (ranges : TreeMap Nat Range) (f : Graph.Function Op Ask) : Together :=
  let range (x : Place) : Range := ranges.getD x.id ⟨0, 0⟩
  let isLong (x : Place) : Bool := (range x).first + 1 < (range x).stop
  let (_, t) := f.blocks.foldl (init := (({} : TreeMap Nat Nat), ({} : Together))) fun (declared, t) b =>
    let t := b.phis.foldl (init := t) fun t φ =>
      let r := range φ.place
      let changesLater := r.first + 1 != r.stop && b.first < r.stop
      -- a variable that the loop writes again
      let comesBack := φ.operands.any fun (_, x) => b.first ≤ (range x).first
      if changesLater || comesBack then t.join (φ.place.id :: (declared[φ.place.decl]?).toList ++ φ.operands.map (·.2.id)) else t
    b.instrs.foldl (init := (declared, t)) fun (declared, t) i =>
      let look := C.look i
      let declare (m : TreeMap Nat Nat) (x : Place) := m.insertIfNew x.decl x.id
      -- what the instruction can change, but for globals
      let changed (x : Place) : Bool := (range x).has i.id && 0 < (range x).first
      let own := if isLong i.lvalue || look.makes types i.lvalue then [i.lvalue] else []
      let (declared, xs) := match look with
        | .declare _ x | .declareContext _ x => (declare declared x, [])
        | .store _ x y | .storeContext _ x y => (declare declared x, (if isLong x then [x] else []) ++ if changed y then [y] else [])
        | .pattern _ _ parts y => (parts.foldl (fun m p => declare m p.place) declared, (parts.map Part.place).filter isLong ++ if changed y then [y] else [])
        -- what gets the method is in the same scope as the call
        | .callMethod _ m _ => (declared, (reads C inners i).filter changed ++ [m])
        | .jsx _ _ _ _ parts | .jsxFragment _ parts => (declared, (reads C inners i).filter changed ++ parts)
        | _ => (declared, (reads C inners i).filter changed)
      let xs := own ++ xs
      (declared, if xs.isEmpty then t else t.join (xs.map Place.id))
  t

/-- `next` is the first number for a scope. -/
def inferReactiveScopeVariables {Op Ask : Type} (C : Context Op Ask) (types : Types) (inners : Inners Op Ask) (ranges : TreeMap Nat Range) (next : Nat) (f : Graph.Function Op Ask) : Except String Scopes := do
  let t := together C types inners ranges f
  let range (x : Nat) : Range := ranges.getD x ⟨0, 0⟩
  let (s, _) := t.order.foldl (init := (({} : Scopes), ({} : TreeMap Nat Nat))) fun (s, ids) x =>
    let root := t.of x
    match ids[root]? with
    | none => let c := next + ids.size; ({ s with of := s.of.insert x c, ranges := s.ranges.insert c (range x) }, ids.insert root c)
    | some c =>
      let r := s.ranges.getD c ⟨0, 0⟩
      let q := range x
      ({ s with of := s.of.insert x c, ranges := s.ranges.insert c ⟨if r.first = 0 then q.first else if q.first = 0 then r.first else min r.first q.first, max r.stop q.stop⟩ }, ids)
  let last := f.blocks.foldl (fun n b => b.instrs.foldl (fun n i => max n i.id) (max n b.lastId)) 0
  for (c, r) in s.ranges.toList do
    if r.first = 0 || r.stop = 0 || last + 1 < r.stop then throw s!"the scope {c} goes from {r.first} to {r.stop}"
  return { s with origin := s.of }

end ReactCompiler.Choose
