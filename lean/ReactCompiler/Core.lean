/-!
# What a function does, apart from what its instructions do

Every pass works on functions in some *form*: as blocks with jumps between them, as a tree, or as text. What an instruction does (load a property, call something) is the same in each
of them, and most passes don't look at it. So the two are apart here:

- a `Meaning` says what the instructions do. For JavaScript that is lean-web's machine (`ReactCompiler.Code`). The proofs of most passes hold for every meaning.
- a `Form` says how a function is written, and which instruction comes next.

A run goes back and forth between the two: a function runs an instruction, that calls a function of the program, and so on. Whoever uses the functions is an instruction on its
way, too, at the bottom. So what holds for every such beginning holds whoever calls the functions, in any order and as often as they like (spec 001 FR2).
-/

namespace ReactCompiler

/-- How a call or an instruction ends: with a value, or with one that is thrown. -/
inductive End (Value : Type) where
  | value (v : Value)
  | thrown (v : Value)
deriving DecidableEq, Repr

/-- With its value changed. -/
def End.map {V W : Type} (k : V → W) : End V → End W
  | .value v => .value (k v)
  | .thrown v => .thrown (k v)

/-- What one step of an instruction comes to. -/
inductive Progress (Going Value World Choice Fn : Type) where
  /-- It goes on. -/
  | next (g : Going)
  /-- It waits for something from outside; `none` where that can't come. -/
  | needs (k : Choice → Option Going)
  /-- It calls a function of the program, and goes on with `Meaning.back` when that has ended. -/
  | calls (f : Fn) (args : List Value) (w : World)
  | ends (e : End Value) (w : World)
  /-- Nothing is known of what comes here, and nothing is claimed. -/
  | stops

/-- What the instructions are, and what they do. -/
structure Meaning where
  /-- What an instruction does, without its operands: "add", "load the property x". -/
  Op : Type
  Value : Type
  /-- All there is beside the variables of the functions that are running: the store and the host. -/
  World : Type
  /-- An instruction on its way. -/
  Going : Type
  /-- What comes from outside. -/
  Choice : Type
  /-- The functions of the program, by name. Their bodies are no part of the meaning, so a pass can change them. -/
  Fn : Type
  /-- Questions about values that need no instruction: is it true, is it *null* or *undefined*, are the two the same. -/
  Ask : Type
  answer : Ask → List Value → Bool
  /-- What a variable has that is declared and not written yet, and what `a?.b` gives when there is no `a`. -/
  undefined : Value
  /-- An instruction that writes several variables ends with one value that stands for all of them. These are the single ones. -/
  parts : Value → List Value
  start : Op → List Value → World → Going
  step : Going → Progress Going Value World Choice Fn
  /-- How an instruction goes on when the function that it called has ended. -/
  back : Going → End Value → World → Going

/-- What a function that is running does next. -/
inductive Turn (M : Meaning) (Place : Type) where
  /-- It goes to another place without an instruction: a jump, or a copy from one variable to another. -/
  | goes (p : Place)
  | runs (op : M.Op) (args : List M.Value)
  | ends (e : End M.Value)
  /-- As `Progress.stops`. -/
  | stops

/-- A way to write the body of a function. -/
structure Form (M : Meaning) where
  Body : Type
  /-- Where a function is, and what its variables are. -/
  Place : Type
  enter : Body → List M.Value → Place
  turn : Body → Place → Turn M Place
  /-- Where it goes on when its instruction has ended. -/
  after : Body → Place → End M.Value → Place
  /-- The same place, when each value in its variables is changed by a function. -/
  map : (M.Value → M.Value) → Place → Place

variable {M : Meaning}

/-- The bodies of all functions. -/
abbrev Program (F : Form M) := M.Fn → F.Body

/-- What waits below: a function for its instruction, or an instruction for the function that it called. -/
inductive Layer (F : Form M) where
  | function (f : M.Fn) (p : F.Place)
  | instr (g : M.Going)

/-- What is running. -/
inductive Now (F : Form M) where
  | function (f : M.Fn) (p : F.Place) (w : M.World)
  | instr (g : M.Going)

structure Conf (F : Form M) where
  now : Now F
  below : List (Layer F)

/-- What one step of a run comes to. -/
inductive Stage (F : Form M) where
  | next (c : Conf F)
  | needs (g : M.Going) (k : M.Choice → Option (Conf F))
  | ended (e : End M.Value) (w : M.World)
  | stopped

section
variable {F : Form M} (P : Program F)

/-- What is below goes on. -/
def goesBack (e : End M.Value) (w : M.World) : List (Layer F) → Stage F
  | [] => .ended e w
  | .function f p :: below => .next ⟨.function f (F.after (P f) p e) w, below⟩
  | .instr g :: below => .next ⟨.instr (M.back g e w), below⟩

def step : Conf F → Stage F
  | ⟨.instr g, below⟩ => match M.step g with
    | .next g' => .next ⟨.instr g', below⟩
    | .needs k => .needs g fun x => (k x).map fun g' => ⟨.instr g', below⟩
    | .calls f args w => .next ⟨.function f (F.enter (P f) args) w, .instr g :: below⟩
    | .ends e w => goesBack P e w below
    | .stops => .stopped
  | ⟨.function f p w, below⟩ => match F.turn (P f) p with
    | .goes p' => .next ⟨.function f p' w, below⟩
    | .runs op args => .next ⟨.instr (M.start op args w), .function f p :: below⟩
    | .ends e => goesBack P e w below
    | .stops => .stopped

/-- What one sees of a run: that it waits for something from outside, and for what, or how it ended. -/
inductive Seen (M : Meaning) where
  | waits (g : M.Going)
  | ended (e : End M.Value) (w : M.World)

/-- With these choices, one after the other, the run comes to this. -/
inductive Shows : Conf F → List M.Choice → Seen M → Prop where
  | waits {c g k} (h : step P c = .needs g k) : Shows c [] (.waits g)
  | ended {c e w} (h : step P c = .ended e w) : Shows c [] (.ended e w)
  | next {c c' cs s} (h : step P c = .next c') (hr : Shows c' cs s) : Shows c cs s
  | choice {c g k x c' cs s} (h : step P c = .needs g k) (hx : k x = some c') (hr : Shows c' cs s) : Shows c (x :: cs) s

/-- Some steps without a choice. -/
inductive Steps : Nat → Conf F → Conf F → Prop where
  | zero {c} : Steps 0 c c
  | succ {n c c' c''} (h : step P c = .next c') (hr : Steps n c' c'') : Steps (n + 1) c c''

/-- With these choices the run goes on for ever, and asks for no more. -/
inductive Forever : Conf F → List M.Choice → Prop where
  | here {c} (h : ∀ n, ∃ c', Steps P n c c') : Forever c []
  | next {c c' cs} (h : step P c = .next c') (hr : Forever c' cs) : Forever c cs
  | choice {c g k x c' cs} (h : step P c = .needs g k) (hx : k x = some c') (hr : Forever c' cs) : Forever c (x :: cs)

end

/-! ## When two programs are the same -/

/-- Two lists that go together, element by element. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons {a b as bs} (h : R a b) (hs : Pairs R as bs) : Pairs R (a :: as) (b :: bs)

theorem Pairs.mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β} (hs : Pairs R as bs) : Pairs S as bs := by
  induction hs with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (h _ _ ha) ih

inductive End.Alike {V : Type} (R : V → V → Prop) : End V → End V → Prop where
  | value {v w} (h : R v w) : Alike R (.value v) (.value w)
  | thrown {v w} (h : R v w) : Alike R (.thrown v) (.thrown w)

theorem End.Alike.mono {V : Type} {R S : V → V → Prop} (h : ∀ v w, R v w → S v w) {e f : End V} (he : End.Alike R e f) : End.Alike S e f := by
  cases he with
  | value hv => exact .value (h _ _ hv)
  | thrown hv => exact .thrown (h _ _ hv)

/-- When nobody can tell two worlds apart: the objects are elsewhere in memory, and there is other garbage. A `Match` says which object of the one world is which of the other.
It grows while both make new objects. -/
structure Likeness (M : Meaning) where
  Match : Type
  later : Match → Match → Prop
  value : Match → M.Value → M.Value → Prop
  world : Match → M.World → M.World → Prop
  /-- Two instructions on their way, which have the world with them. -/
  going : Match → M.Going → M.Going → Prop
  /-- Two instructions that wait for a function that they called. The world is not with them. -/
  waiting : Match → M.Going → M.Going → Prop
  /-- Two instructions that ask the outside for the same. This has to say all that whoever answers can see: what is asked for, with everything that one can get to from there, and what the
  outside knows already. It can leave out what is only between the functions that are running, such as how many there are. -/
  asks : Match → M.Going → M.Going → Prop
  /-- Two worlds at the end. They can differ in what nobody can look at, such as what a function object holds of the function that made it: it shows in what the object does when it is called,
  and whoever wants to know that calls it before the end. -/
  leaves : Match → M.World → M.World → Prop

namespace Likeness

variable (L : Likeness M)

/-- What one step of two instructions that are alike comes to. Where the first one stops, nothing is said. -/
inductive Steps (m : L.Match) (g h : M.Going) : Progress M.Going M.Value M.World M.Choice M.Fn → Progress M.Going M.Value M.World M.Choice M.Fn → Prop where
  | next {n g' h'} (hn : L.later m n) (hg : L.going n g' h') : Steps m g h (.next g') (.next h')
  | needs {k l} (hk : ∀ x, (k x = none ∧ l x = none) ∨ ∃ n g' h', k x = some g' ∧ l x = some h' ∧ L.later m n ∧ L.going n g' h') : Steps m g h (.needs k) (.needs l)
  | calls {n f vs ws u w} (hn : L.later m n) (ha : Pairs (L.value n) vs ws) (hw : L.world n u w) (hg : L.waiting n g h) : Steps m g h (.calls f vs u) (.calls f ws w)
  | ends {n d e u w} (hn : L.later m n) (he : End.Alike (L.value n) d e) (hw : L.world n u w) : Steps m g h (.ends d u) (.ends e w)
  | stops {p} : Steps m g h .stops p

/-- What is seen of two runs. -/
inductive Sees (m : L.Match) : Seen M → Seen M → Prop where
  | waits {g h} (hg : L.asks m g h) : Sees m (.waits g) (.waits h)
  | ended {d e u w} (he : End.Alike (L.value m) d e) (hw : L.leaves m u w) : Sees m (.ended d u) (.ended e w)

/-- The instructions can't tell either: what is alike does the same. For JavaScript this is what lean-web-facts proves of the machine (`Facts.step_goes`). -/
structure Lawful : Prop where
  refl : ∀ m, L.later m m
  trans : ∀ {m n o}, L.later m n → L.later n o → L.later m o
  value_later : ∀ {m n v w}, L.later m n → L.value m v w → L.value n v w
  waiting_later : ∀ {m n g h}, L.later m n → L.waiting m g h → L.waiting n g h
  /-- Everything is like itself. -/
  self : ∀ g, ∃ m, L.going m g g
  going_asks : ∀ {m g h}, L.going m g h → L.asks m g h
  /-- What can come to the one that asks can come to the other. -/
  asks_same : ∀ {m g h k l}, L.asks m g h → M.step g = .needs k → M.step h = .needs l → ∀ x, k x = none ↔ l x = none
  world_leaves : ∀ {m u w}, L.world m u w → L.leaves m u w
  /-- What is like something that is like a third one is like that, too. -/
  comp : ∀ {m n s t u}, L.Sees m s t → L.Sees n t u → ∃ o, L.Sees o s u
  answer : ∀ {m vs ws} (a : M.Ask), Pairs (L.value m) vs ws → M.answer a vs = M.answer a ws
  undefined : ∀ m, L.value m M.undefined M.undefined
  parts : ∀ {m v w}, L.value m v w → Pairs (L.value m) (M.parts v) (M.parts w)
  start : ∀ {m vs ws u w} (op : M.Op), Pairs (L.value m) vs ws → L.world m u w → L.going m (M.start op vs u) (M.start op ws w)
  step : ∀ {m g h}, L.going m g h → L.Steps m g h (M.step g) (M.step h)
  back : ∀ {m g h d e u w}, L.waiting m g h → End.Alike (L.value m) d e → L.world m u w → L.going m (M.back g d u) (M.back h e w)

/-- Only what is equal is alike. -/
def equal (M : Meaning) : Likeness M where
  Match := Unit
  later _ _ := True
  value _ := Eq
  world _ := Eq
  going _ := Eq
  waiting _ := Eq
  asks _ := Eq
  leaves _ := Eq

end Likeness

theorem Pairs.eq {α : Type} {as bs : List α} (h : Pairs Eq as bs) : as = bs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [h, ih]

theorem Pairs.refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ as : List α, Pairs R as as
  | [] => .nil
  | a :: as => .cons (h a) (Pairs.refl h as)

theorem End.Alike.eq {V : Type} {d e : End V} (h : End.Alike Eq d e) : d = e := by cases h <;> (rename_i h; rw [h])

theorem End.Alike.refl {V : Type} {R : V → V → Prop} (h : ∀ v, R v v) : ∀ e : End V, End.Alike R e e
  | .value v => .value (h v)
  | .thrown v => .thrown (h v)

theorem Likeness.equal_lawful (M : Meaning) : (Likeness.equal M).Lawful where
  refl _ := trivial
  trans _ _ := trivial
  value_later _ h := h
  waiting_later _ h := h
  self g := ⟨(), rfl⟩
  going_asks h := h
  asks_same h hk hl x := by cases h; rw [hk] at hl; cases hl; rfl
  world_leaves h := h
  comp h h' := by
    refine ⟨(), ?_⟩
    cases h with
    | waits h => cases h; exact h'
    | ended he hw => cases he.eq; cases hw; exact h'
  answer _ h := by rw [Pairs.eq h]
  undefined _ := rfl
  parts h := by rw [show _ = _ from h]; exact Pairs.refl (fun _ => rfl) _
  start _ h hw := by rw [Pairs.eq h, show _ = _ from hw]; rfl
  step {m g h} hg := by
    cases hg
    cases M.step g with
    | next g' => exact .next (n := ()) trivial rfl
    | needs k => exact .needs fun x => by cases k x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some g' => exact .inr ⟨(), g', g', rfl, rfl, trivial, rfl⟩
    | calls f vs w => exact .calls (n := ()) trivial (Pairs.refl (fun _ => rfl) vs) rfl rfl
    | ends e w => exact .ends (n := ()) trivial (End.Alike.refl (fun _ => rfl) e) rfl
    | stops => exact .stops
  back h he hw := by rw [show _ = _ from h, he.eq, show _ = _ from hw]; rfl

/-- Whoever uses the functions sees the same of the second program as of the first one: whatever it does with them, and whatever comes from outside. Where the first one stops,
nothing is claimed. The two can be written in different forms. -/
def Same (L : Likeness M) {F G : Form M} (P : Program F) (Q : Program G) : Prop :=
  ∀ (g : M.Going) (cs : List M.Choice),
    (∀ s, Shows P ⟨.instr g, []⟩ cs s → ∃ m s', L.Sees m s s' ∧ Shows Q ⟨.instr g, []⟩ cs s') ∧ (Forever P ⟨.instr g, []⟩ cs → Forever Q ⟨.instr g, []⟩ cs)

theorem Same.trans {L : Likeness M} (hL : L.Lawful) {F G H : Form M} {P : Program F} {Q : Program G} {R : Program H} (h : Same L P Q) (h' : Same L Q R) : Same L P R :=
  fun g cs => by
    refine ⟨fun s hs => ?_, fun hs => (h' g cs).2 ((h g cs).2 hs)⟩
    obtain ⟨m, t, ht, hs⟩ := (h g cs).1 s hs
    obtain ⟨n, u, hu, hs⟩ := (h' g cs).1 t hs
    obtain ⟨o, ho⟩ := hL.comp ht hu
    exact ⟨o, u, ho, hs⟩

/-- Programs that are the same up to equality are the same up to any likeness. -/
theorem Same.of_equal {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) {F G : Form M} {P : Program F} {Q : Program G}
    (h : Same (.equal M) P Q) : Same L P Q := fun g cs => by
  refine ⟨fun s hs => ?_, (h g cs).2⟩
  obtain ⟨_, t, ht, hs⟩ := (h g cs).1 s hs
  cases ht with
  | waits hg =>
    cases hg
    obtain ⟨m, hm⟩ := hL.self _
    exact ⟨m, _, .waits (hL.going_asks hm), hs⟩
  | ended he hw =>
    cases he.eq; cases hw
    obtain ⟨m, hm⟩ := hv _ _
    exact ⟨m, _, hm, hs⟩

end ReactCompiler
