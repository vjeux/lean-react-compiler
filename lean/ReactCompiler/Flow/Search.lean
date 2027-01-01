import ReactCompiler.Flow.Check
import ReactCompiler.Flow.Order

/-!
# The search for what the check needs

`Plan.holds` compares two functions when it is told where their ways come together and what is known there. This is found here, by going through both functions until nothing new turns up.
Nobody has to trust it: when it finds something wrong, or nothing, the check says no.

The second function goes first. Where it comes to a point at which ways come together, the first one goes on until it is at the same point.
-/

namespace ReactCompiler

open Std (HashMap HashSet)

/-- What one has to tell of two charts. -/
structure Hints (P Q : Type) where
  /-- A point of the second one at which ways come together. -/
  head : Q → Bool
  /-- The first one is where the second one is, when that is at such a point. -/
  synced : P → Q → Bool := fun _ _ => true
  /-- Or it goes on as far as it can by itself, when one can't tell from the points. -/
  ahead : Bool := false
  /-- Whether instructions can be missing in the second one. -/
  drops : Bool := true
  /-- A number for a point of the second one. Different points can have the same. -/
  key : Q → Nat
  /-- The variables that matter from here on, of the first one and of the second one. -/
  live : P → Q → (Nat → Bool) × (Nat → Bool)
  /-- Variables that go together at the beginning, beside the parameters. -/
  first : List (Nat × Nat)
  /-- After how many steps without coming to such a point it gives up. -/
  fuel : Nat

namespace Search

open Check

variable {M : Meaning} {N : Known M} {P Q : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq M.Op] [DecidableEq M.Ask]
  (c : Chart M.Op M.Ask P) (d : Chart M.Op M.Ask Q) (h : Hints P Q)

/-- The answer is known. -/
def asked (facts : List (Nat × N.Const)) (ask : M.Ask) (x : Nat) : Bool := ((facts.lookup x).bind (N.answer ask)).isSome

/-- The first one can go on by itself. -/
def goes (s : State N P Q) : Bool := match c.act s.left with
  | .goes _ => true
  | .asks ask x _ _ => asked s.facts.left ask x
  | .runs op args .. => (N.gives op (args.map (s.facts.left.lookup ·))).isSome
  | _ => false

/-- It can do so whatever is known. So it comes to the same point on all ways. -/
def drifts (s : State N P Q) : Bool := match c.act s.left with
  | .goes _ => true
  | .runs op args .. => (N.gives op (args.map fun _ => none)).isSome
  | _ => false

/-- Whether it's at an entry. -/
def arrives (turned moved : Bool) (s : State N P Q) : Bool := turned && moved && h.head s.right && if h.ahead then !drifts c s else h.synced s.left s.right

/-- Who goes on, when it's at no entry. -/
def choose (turned moved : Bool) (s : State N P Q) : Step :=
  let a := c.act s.left
  let b := d.act s.right
  let goes := goes c s
  let drops : Bool := match a with
    | .runs op .. => h.drops && N.idle op
    | _ => false
  let next : Step := match b with
    | .goes _ => .right
    | .asks ask y _ _ => if asked s.facts.right ask y then .right else if goes || drops then .left else .both
    | .runs op args y _ _ _ =>
      if (N.gives op (args.map (s.facts.right.lookup ·))).isSome then .right
      else if goes then .left
      else match a with
        | .runs _ _ x _ _ _ => if drops && x != y then .left else .both
        | _ => .both
    | _ => if goes || drops then .left else .both
  match a with
  | .stops => .left
  | _ => if moved && h.head s.right && (if h.ahead then drifts c s else if turned then !h.synced s.left s.right else goes) then .left else next

/-- Where a way from here arrives, or why it can't go on. As `Check.check`. -/
def explore : Nat → (turned moved : Bool) → State N P Q → Except String (List (State N P Q))
  | 0, _, _, _ => .error "too long"
  | n + 1, turned, moved, s =>
    if arrives c h turned moved s then .ok [s]
    else match choose c d h turned moved s with
    | .arrive _ => .error "arrive"
    | .left => match c.act s.left with
      | .stops => .ok []
      | .goes e => explore n true moved ⟨e.to, s.right, s.facts.goLeft N.undefined e.moves⟩
      | .asks ask x yes no => match (s.facts.left.lookup x).bind (N.answer ask) with
        | some true => explore n true moved ⟨yes.to, s.right, s.facts.goLeft N.undefined yes.moves⟩
        | some false => explore n true moved ⟨no.to, s.right, s.facts.goLeft N.undefined no.moves⟩
        | none => .error "left asks"
      | .runs op args x xs next _ => match N.gives op (args.map (s.facts.left.lookup ·)) with
        | some v => explore n true moved ⟨next, s.right, { s.facts.forgetLeft [x] with left := (x, v) :: (s.facts.forgetLeft [x]).left }⟩
        | none => if N.idle op then explore n true moved ⟨next, s.right, s.facts.forgetLeft (x :: xs)⟩ else .error s!"left runs {x}"
      | .returns _ => .error "left returns"
      | .throws _ => .error "left throws"
      | .picks .. => .error "left picks"
    | .right => match d.act s.right with
      | .goes e => explore n turned true ⟨s.left, e.to, s.facts.goRight N.undefined e.moves⟩
      | .asks ask y yes no => match (s.facts.right.lookup y).bind (N.answer ask) with
        | some true => explore n turned true ⟨s.left, yes.to, s.facts.goRight N.undefined yes.moves⟩
        | some false => explore n turned true ⟨s.left, no.to, s.facts.goRight N.undefined no.moves⟩
        | none => .error "right asks"
      | .runs op args y _ next _ => match N.gives op (args.map (s.facts.right.lookup ·)) with
        | some v => explore n turned true ⟨s.left, next, { s.facts.forgetRight [y] with right := (y, v) :: (s.facts.forgetRight [y]).right }⟩
        | none => .error s!"right runs {y}"
      | _ => .error "right"
    | .both => match c.act s.left, d.act s.right with
      | .stops, _ => .ok []
      | .returns x, .returns y => if s.facts.relatedSource x y then .ok [] else .error "returns something else"
      | .throws x, .throws y => if s.facts.related x y then .ok [] else .error "throws something else"
      | .goes e, .goes e' => explore n true true (.follow s.facts e e')
      | .asks ask x yes no, .asks ask' y yes' no' =>
        if ask = ask' && s.facts.related x y then do
          let a ← explore n true true (.follow s.facts yes yes')
          let b ← explore n true true (.follow s.facts no no')
          return a ++ b
        else .error s!"asks for something else: {x} {y}"
      | .picks ask x arms otherwise, .picks ask' y arms' otherwise' =>
        if ask = ask' && s.facts.related x y && arms.length = arms'.length then do
          let a ← (arms.zip arms').mapM fun (a, b) =>
            if s.facts.related a.1 b.1 then explore n true true (.follow s.facts a.2 b.2) else .error "other cases"
          let b ← explore n true true (.follow s.facts otherwise otherwise')
          return a.flatten ++ b
        else .error "picks something else"
      | .runs op args x xs next caught, .runs op' args' y ys next' caught' =>
        if s.facts.fits op args op' args' && xs.length = ys.length then do
          let a ← explore n true true ⟨next, next', s.facts.wrote (x :: xs) (y :: ys)⟩
          if N.calm op then return a
          else match caught, caught' with
            | none, none => return a
            | some (x, e), some (y, e') => return a ++ (← explore n true true (.follow (s.facts.wrote x.toList y.toList) e e'))
            | _, _ => .error "other handlers"
        else .error s!"runs something else: {x} {y}"
      | _, _ => .error "does something else"

/-- What matters from here on. Two constants that are the same go together. -/
def trim (s : State N P Q) : State N P Q :=
  let (live, live') := h.live s.left s.right
  let left := s.facts.left.filter (live ·.1)
  let right := s.facts.right.filter (live' ·.1)
  let same := s.facts.same.filter fun (x, y) => live x && live' y
  let new := left.flatMap fun (x, a) => right.filterMap fun (y, b) => if a = b && !same.contains (x, y) then some (x, y) else none
  { s with facts := { same := new ++ same, left, right } }

/-- What is known on both ways. -/
def meet (a b : Facts N.Const) : Facts N.Const where
  same := a.same.filter fun (x, y) => b.related x y
  left := a.left.filter fun (x, v) => b.left.lookup x = some v
  right := a.right.filter fun (y, v) => b.right.lookup y = some v

/-- The entries that were found, by the numbers of their points. -/
structure Table (N : Known M) (P Q : Type) where
  entries : Array (State N P Q) := #[]
  index : HashMap Nat (List Nat) := {}

def Table.find (t : Table N P Q) (s : State N P Q) : Option Nat :=
  (t.index.getD (h.key s.right) []).find? fun i => match t.entries[i]? with
    | some e => e.left = s.left && e.right = s.right
    | none => false

/-- Goes on from each entry as often as less is known there than before. -/
def run : Nat → List Nat → Table N P Q → Except (String × Option (State N P Q)) (Table N P Q)
  | 0, _, _ => .error ("too many entries", none)
  | _ + 1, [], t => .ok t
  | n + 1, i :: work, t => match t.entries[i]? with
    | none => run n work t
    | some s => match explore c d h h.fuel false false s with
      | .error e => .error (e, some s)
      | .ok states =>
        let (work, t) := states.foldl (init := (work, t)) fun (work, t) s =>
          let s := trim h s
          match t.find h s with
          | none =>
            let i := t.entries.size
            (work ++ [i], { entries := t.entries.push s, index := t.index.insert (h.key s.right) (i :: t.index.getD (h.key s.right) []) })
          | some j => match t.entries[j]? with
            | none => (work, t)
            | some e =>
              let facts := meet e.facts s.facts
              if facts.same.length = e.facts.same.length && facts.left.length = e.facts.left.length && facts.right.length = e.facts.right.length then (work, t)
              else (if work.contains j then work else work ++ [j], { t with entries := t.entries.set! j { e with facts } })
        run n work t

/-- What the check has to be told, or where it doesn't go on. -/
def plan (N : Known M) : Except (String × Option (State N P Q)) (Plan N P Q) := do
  let first := c.params.zip d.params ++ h.first.filter fun (x, _) => !c.params.contains x
  let start : State N P Q := trim h (.follow { same := first } c.start d.start)
  let t ← run c d h (h.fuel * h.fuel) [0] { entries := #[start], index := ({} : HashMap Nat (List Nat)).insert (h.key start.right) [0] }
  return {
    first
    entries := t.entries
    fuel := h.fuel
    next := fun turned moved s => if arrives c h turned moved s then match t.find h s with
        | some i => .arrive i
        | none => .both
      else choose c d h turned moved s }

end Search

end ReactCompiler
