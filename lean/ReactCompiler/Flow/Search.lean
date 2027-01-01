import ReactCompiler.Flow.Check
import ReactCompiler.Flow.Order

/-!
# The search for what the check needs

`Plan.holds` compares two functions when it is told where their ways come together and what is known there. This is found here, by going through both functions until nothing new turns up.
Nobody has to trust it: when it finds something wrong, or nothing, the check says no.

The second function goes first. Where it comes to a point at which ways come together, the first one goes on until it is at the same point.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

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
  /-- Variables of the first one that are read before they have a value. -/
  unset : List Nat
  /-- The same for the second one. -/
  unset' : List Nat
  /-- After how many steps without coming to such a point it gives up. -/
  fuel : Nat

namespace Search

open Check

variable {Op Ask : Type} (N : Knows Op Ask) {P Q : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq Op] [DecidableEq Ask]
  (c : Chart Op Ask P) (d : Chart Op Ask Q) (h : Hints P Q)

/-- The answer is known. -/
def asked (x : Option N.Const) (ask : Ask) : Bool := (x.bind (N.answer ask)).isSome

/-- The first one can go on by itself. -/
def goes (s : State N.Const P Q) : Bool := match c.act s.left with
  | .goes _ => true
  | .asks ask x _ _ => asked N (s.facts.leftConst x) ask
  | .runs op args .. => (N.gives op (args.map s.facts.leftConst)).isSome
  | _ => false

/-- It can do so whatever is known. So it comes to the same point on all ways. An instruction with operands waits for the other one, which may not know what they are. -/
def drifts (s : State N.Const P Q) : Bool := match c.act s.left with
  | .goes _ => true
  | .runs op args .. => args.isEmpty && (N.gives op []).isSome
  | _ => false

/-- Whether it's at an entry. -/
def arrives (turned moved : Bool) (s : State N.Const P Q) : Bool := turned && moved && h.head s.right && if h.ahead then !drifts N c s else h.synced s.left s.right

/-- The second one can compute this by itself. Its operands have to be known then, too, since a variable could have no value. -/
def gives (s : State N.Const P Q) (op : Op) (args : List Nat) : Bool := (N.gives op (args.map s.facts.rightConst)).isSome && args.all fun y => (s.facts.rightConst y).isSome

/-- Who goes on, when it's at no entry. -/
def choose (turned moved : Bool) (s : State N.Const P Q) : Step :=
  let a := c.act s.left
  let b := d.act s.right
  let goes := goes N c s
  let drops : Bool := match a with
    | .runs op .. => h.drops && N.idle op
    | _ => false
  -- When nothing is computed in advance, the two go along with each other also where the values are known. Or one could be a turn of a loop ahead of the other one.
  let together : Bool := h.ahead && match a, b with
    | .asks ask x _ _, .asks ask' y _ _ => ask = ask' && s.facts.related x y
    | .runs op args .., .runs op' args' .. => !args.isEmpty && s.facts.fits N false op args op' args'
    | _, _ => false
  let waits : Bool := h.ahead && drifts N c s && match b with
    | .asks .. => true
    | .runs _ args .. => !args.isEmpty
    | _ => false
  let next : Step := if waits then .left else if together then .both else match b with
    | .goes _ => .right
    | .asks ask y _ _ => if asked N (s.facts.rightConst y) ask then .right else if goes || drops then .left else .both
    | .runs op args y _ _ _ =>
      if gives N s op args then .right
      else if goes then match a with
        -- both give the same constant, but the operands aren't known
        | .runs op' args' .. => if s.facts.fits N false op' args' op args then .both else .left
        | _ => .left
      else match a with
        | .runs _ _ x _ _ _ => if drops && x != y then .left else .both
        | _ => .both
    | _ => if goes || drops then .left else .both
  match a with
  | .stops => .left
  | _ => if moved && h.head s.right && (if h.ahead then drifts N c s else if turned then !h.synced s.left s.right else goes) then .left else next

/-- Where a way from here arrives, or why it can't go on. As `Check.check`. -/
def explore : Nat → (turned moved : Bool) → State N.Const P Q → Except String (List (State N.Const P Q))
  | 0, _, _, _ => .error "too long"
  | n + 1, turned, moved, s =>
    if arrives N c h turned moved s then .ok [s]
    else match choose N c d h turned moved s with
    | .arrive _ => .error "arrive"
    | .left => match c.act s.left with
      | .stops => .ok []
      | .goes e => explore n true moved ⟨e.to, s.right, s.facts.goLeft N.undefined e.moves⟩
      | .asks ask x yes no => match (s.facts.leftConst x).bind (N.answer ask) with
        | some true => explore n true moved ⟨yes.to, s.right, s.facts.goLeft N.undefined yes.moves⟩
        | some false => explore n true moved ⟨no.to, s.right, s.facts.goLeft N.undefined no.moves⟩
        | none => .error "left asks"
      | .runs op args x xs next _ => match N.gives op (args.map s.facts.leftConst) with
        | some v => explore n true moved ⟨next, s.right, { s.facts with left := s.facts.left.insert x (.const v) }⟩
        | none => if N.idle op then explore n true moved ⟨next, s.right, { s.facts with left := forget s.facts.left (x :: xs) }⟩ else .error s!"left runs {x}"
      | .returns _ => .error "left returns"
      | .throws _ => .error "left throws"
      | .picks .. => .error "left picks"
    | .right => match d.act s.right with
      | .goes e => explore n turned true ⟨s.left, e.to, s.facts.goRight N.undefined e.moves⟩
      | .asks ask y yes no => match (s.facts.rightConst y).bind (N.answer ask) with
        | some true => explore n turned true ⟨s.left, yes.to, s.facts.goRight N.undefined yes.moves⟩
        | some false => explore n turned true ⟨s.left, no.to, s.facts.goRight N.undefined no.moves⟩
        | none => .error "right asks"
      | .runs op args y _ next _ => match N.gives op (args.map s.facts.rightConst) with
        | some v => explore n turned true ⟨s.left, next, { s.facts with right := s.facts.right.insert y (.const v) }⟩
        | none => .error s!"right runs {y}"
      | _ => .error "right"
    | .both => match c.act s.left, d.act s.right with
      | .stops, _ => .ok []
      | .returns x, .returns y => if s.facts.relatedSource N.undefined x y then .ok [] else .error "returns something else"
      | .throws x, .throws y => if s.facts.related x y then .ok [] else .error "throws something else"
      | .goes e, .goes e' => explore n true true (.follow N.undefined s.facts e e')
      | .asks ask x yes no, .asks ask' y yes' no' =>
        if ask = ask' && s.facts.related x y then do
          let a ← explore n true true (.follow N.undefined s.facts yes yes')
          let b ← explore n true true (.follow N.undefined s.facts no no')
          return a ++ b
        else .error s!"asks for something else: {x} {y}"
      | .picks ask x arms otherwise, .picks ask' y arms' otherwise' =>
        if ask = ask' && s.facts.related x y && arms.length = arms'.length then do
          let a ← (arms.zip arms').mapM fun (a, b) =>
            if s.facts.related a.1 b.1 then explore n true true (.follow N.undefined s.facts a.2 b.2) else .error "other cases"
          let b ← explore n true true (.follow N.undefined s.facts otherwise otherwise')
          return a.flatten ++ b
        else .error "picks something else"
      | .runs op args x xs next caught, .runs op' args' y ys next' caught' =>
        if s.facts.fits N false op args op' args' && xs.length = ys.length then do
          let a ← explore n true true ⟨next, next', s.facts.wrote (x :: xs) (y :: ys)⟩
          if N.calm op then return a
          else match caught, caught' with
            | none, none => return a
            | some (x, e), some (y, e') => return a ++ (← explore n true true (.follow N.undefined (s.facts.wrote x.toList y.toList) e e'))
            | _, _ => .error "other handlers"
        else .error s!"runs something else: {x} {y}"
      | _, _ => .error "does something else"

/-- The numbers that are there. -/
def numbers {C : Type} (m : TreeMap Nat (Class C)) : TreeSet Nat := m.foldl (init := {}) fun s _ k => match k with
  | .number n => s.insert n
  | _ => s

/-- What matters from here on. A number that only one of the two functions has is of no use. In an entry it would do harm: this state can have a number there that isn't the same everywhere. -/
def trim (s : State N.Const P Q) : State N.Const P Q :=
  let (live, live') := h.live s.left s.right
  let left := s.facts.left.filter fun x _ => live x
  let right := s.facts.right.filter fun y _ => live' y
  let keep (there : TreeSet Nat) (_ : Nat) (k : Class N.Const) : Bool := match k with
    | .number n => there.contains n
    | _ => true
  { s with facts := { s.facts with left := left.filter (keep (numbers right)), right := right.filter (keep (numbers left)) } }

/-- What is known on both ways. Variables go together when they do so on each of them: then they have the same pair of numbers. -/
def meet (a b : Facts N.Const) : Facts N.Const := Id.run do
  -- A number for each constant, too.
  let consts := (a.right.values ++ b.right.values).foldl (init := ([] : List N.Const)) fun cs k => match k with
    | .const c => if cs.contains c then cs else cs ++ [c]
    | _ => cs
  let code : Class N.Const → Nat
    | .number n => 2 * n + 2
    | .const c => 2 * (consts.idxOf c) + 1
    | .nothing => 0
  let mut names : TreeMap Nat (TreeMap Nat (Class N.Const)) := {}
  let mut firsts : TreeMap Nat (Class N.Const) := {}
  let mut seconds : TreeMap Nat (Class N.Const) := {}
  let mut fresh := 0
  let mut right := {}
  for (y, k) in a.right do
    if let some k' := b.right[y]? then
      let known := (names.getD (code k) {})[code k']?
      let new : Class N.Const := match known, k with
        | some n, _ => n
        | none, .number _ => .number fresh
        | none, _ => if k = k' then k else .number fresh
      if known.isNone then
        fresh := fresh + 1
        names := names.insert (code k) ((names.getD (code k) {}).insert (code k') new)
        firsts := firsts.insertIfNew (code k) new
        seconds := seconds.insertIfNew (code k') new
      right := right.insert y new
  let mut left := {}
  for (x, k) in a.left do
    if let some k' := b.left[x]? then
      let known := (names.getD (code k) {})[code k']?
      -- One that has nothing on one of the ways goes with any variable there, and best with one that has nothing either.
      let new : Option (Class N.Const) := match k, k' with
        | .nothing, .nothing => some .nothing
        | .nothing, k' => known <|> seconds[code k']? <|> (match k' with | .const _ => some k' | _ => none)
        | k, .nothing => known <|> firsts[code k]? <|> (match k with | .const _ => some k | _ => none)
        | k, k' => (match k with | .const _ => if k = k' then some k else none | _ => none) <|> known
      if let some new := new then left := left.insert x new
  return { left, right, fresh }

/-- The entries that were found, by the numbers of their points. -/
structure Table (C P Q : Type) where
  entries : Array (State C P Q) := #[]
  index : TreeMap Nat (List Nat) := {}

def Table.find (t : Table N.Const P Q) (s : State N.Const P Q) : Option Nat :=
  (t.index.getD (h.key s.right) []).find? fun i => match t.entries[i]? with
    | some e => e.left = s.left && e.right = s.right
    | none => false

/-- Goes on from each entry as often as less is known there than before. -/
def run : Nat → List Nat → Table N.Const P Q → Except (String × Option (State N.Const P Q)) (Table N.Const P Q)
  | 0, _, _ => .error ("too many entries", none)
  | _ + 1, [], t => .ok t
  | n + 1, i :: work, t => match t.entries[i]? with
    | none => run n work t
    | some s => match explore N c d h h.fuel false false s with
      | .error e => .error (e, some s)
      | .ok states =>
        let (work, t) := states.foldl (init := (work, t)) fun (work, t) s =>
          let s := trim N h s
          match t.find N h s with
          | none =>
            let i := t.entries.size
            (work ++ [i], { entries := t.entries.push s, index := t.index.insert (h.key s.right) (i :: t.index.getD (h.key s.right) []) })
          | some j => match t.entries[j]? with
            | none => (work, t)
            | some e =>
              if s.facts.implies e.facts then (work, t)
              else (if work.contains j then work else work ++ [j], { t with entries := t.entries.set! j (trim N h { e with facts := meet N e.facts s.facts }) })
        run n work t

/-- What the check has to be told, or where it doesn't go on. -/
def plan : Except (String × Option (State N.Const P Q)) (Plan N.Const P Q) := do
  let unset := h.unset.filter (!c.params.contains ·)
  let unset' := h.unset'.filter (!d.params.contains ·)
  let start : State N.Const P Q := trim N h (.follow N.undefined (Plan.first N.undefined c.params d.params unset unset') c.start d.start)
  let t ← run N c d h (h.fuel * h.fuel) [0] { entries := #[start], index := ({} : TreeMap Nat (List Nat)).insert (h.key start.right) [0] }
  return {
    unset, unset'
    entries := t.entries
    fuel := h.fuel
    next := fun turned moved s => if arrives N c h turned moved s then match t.find N h s with
        | some i => .arrive i
        | none => .both
      else choose N c d h turned moved s }

end Search

end ReactCompiler
