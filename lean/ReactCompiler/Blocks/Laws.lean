import ReactCompiler.Safe

/-!
# What the instructions have to keep to

A block can be skipped when a run of it would give what an earlier one gave. That is so because of what instructions are like, in any language that has objects:

- An instruction looks at some objects, and at who is running. In another world where these are the same it does the same, only its new objects are elsewhere (`Footing.Lawful.step`).
- What it doesn't know of isn't changed (`Extends.still`).
- It has no object that isn't there (`Memory.Whole`).

These are the laws that the theorem about blocks rests on (`ReactCompiler.Blocks.safe`). For JavaScript they are theorems about the steps of ECMA-262.
-/

namespace ReactCompiler

variable {M : Meaning}

/-- Only these objects are in it: whatever becomes of the others, it's the same. -/
def Only {Ref X : Type} (on : (Ref → Ref) → X → X) (S : Ref → Prop) (x : X) : Prop := ∀ s t : Ref → Ref, (∀ r, S r → s r = t r) → on s x = on t x

/-- A replacement that leaves two of these objects two. -/
def Apart {Ref : Type} (s : Ref → Ref) (S : Ref → Prop) : Prop := ∀ r t, S r → S t → s r = s t → r = t

namespace Memory

variable (mem : Memory M)

/-- There is an object. -/
def Has (w : M.World) (r : mem.Ref) : Prop := mem.cell w r ≠ none

/-- It was made between the two. -/
def New (w w' : M.World) (r : mem.Ref) : Prop := ¬mem.Has w r ∧ mem.Has w' r

/-- Nothing in this world has an object that isn't there. -/
structure Whole (w : M.World) : Prop where
  cells : ∀ {r x}, mem.cell w r = some x → Only mem.onCell (mem.Has w) x
  rest : Only mem.onRest (mem.Has w) (mem.rest w)

end Memory

/-- The world after a step, where the step says it. -/
def Progress.world? (mem : Memory M) : Progress M.Going M.Value M.World M.Choice M.Fn → Option M.World
  | .next g => some (mem.world g)
  | .calls _ _ w => some w
  | .ends _ w => some w
  | .needs _ | .stops => none

def End.val {V : Type} : End V → V
  | .value v | .thrown v => v

/-- What an instruction looks at, and when two of them are the same instruction in two worlds that are the same as far as it looks. -/
structure Footing (mem : Memory M) where
  /-- It has no object that isn't there. -/
  whole : M.Going → Prop
  /-- Whoever knows only these objects can make the next step. -/
  sees : (mem.Ref → Prop) → M.Going → Prop
  /-- To the instructions of a block there is no difference in who is running. -/
  meets : mem.Rest → mem.Rest → Prop
  /-- The same instruction, in two worlds where these objects are the same. `s` says where an object of the first one is in the second one. -/
  going : (mem.Ref → mem.Ref) → (mem.Ref → Prop) → M.Going → M.Going → Prop
  /-- The same while both wait for a function. -/
  waiting : (mem.Ref → mem.Ref) → M.Going → M.Going → Prop

section
variable {mem : Memory M}

/-- Two worlds that are the same as far as these objects go. -/
structure Footing.Fits (F : Footing mem) (s : mem.Ref → mem.Ref) (V : mem.Ref → Prop) (u w : M.World) : Prop where
  cells : ∀ r, V r → mem.cell w (s r) = (mem.cell u r).map (mem.onCell s)
  rest : F.meets (mem.rest u) (mem.rest w)

/-- After a step from `u` to `u'`, and the same one from `w` to `w'`: where the new objects are, and what hasn't changed in the second world. -/
structure Extends (s s' : mem.Ref → mem.Ref) (V : mem.Ref → Prop) (u u' w w' : M.World) : Prop where
  same : ∀ r, mem.Has u r → s' r = s r
  new : ∀ r, mem.New u u' r → mem.New w w' (s' r)
  all : ∀ r, mem.New w w' r → ∃ t, mem.New u u' t ∧ s' t = r
  apart : Apart s' (mem.Has u')
  /-- An object that it doesn't know stays as it is. -/
  still : ∀ r, mem.Has w r → (∀ t, V t → s t ≠ r) → mem.cell w' r = mem.cell w r

/-- These objects, and the new ones. -/
def with_ (mem : Memory M) (V : mem.Ref → Prop) (u u' : M.World) : mem.Ref → Prop := fun r => V r ∨ mem.New u u' r

/-- What one step comes to for the same instruction in two worlds. Nothing is said where it waits for something from outside. -/
inductive Footing.Steps (F : Footing mem) (s : mem.Ref → mem.Ref) (V : mem.Ref → Prop) (g h : M.Going) :
    Progress M.Going M.Value M.World M.Choice M.Fn → Progress M.Going M.Value M.World M.Choice M.Fn → Prop where
  | next {s' g' h'} (he : Extends s s' V (mem.world g) (mem.world g') (mem.world h) (mem.world h')) (hg : F.going s' (with_ mem V (mem.world g) (mem.world g')) g' h') :
      Steps F s V g h (.next g') (.next h')
  | calls {s' f vs u w} (he : Extends s s' V (mem.world g) u (mem.world h) w) (hf : F.Fits s' (with_ mem V (mem.world g) u) u w) (hw : F.waiting s' g h) :
      Steps F s V g h (.calls f vs u) (.calls f (vs.map (mem.onValue s')) w)
  | ends {s' e u w} (he : Extends s s' V (mem.world g) u (mem.world h) w) (hf : F.Fits s' (with_ mem V (mem.world g) u) u w) :
      Steps F s V g h (.ends e u) (.ends (e.map (mem.onValue s')) w)
  | needs {k l} : Steps F s V g h (.needs k) (.needs l)
  | stops {p} : Steps F s V g h .stops p

/-- The laws. -/
structure Footing.Lawful (F : Footing mem) : Prop where
  -- what comes of something when objects are replaced
  value_id : ∀ v, mem.onValue id v = v
  value_comp : ∀ s t v, mem.onValue s (mem.onValue t v) = mem.onValue (s ∘ t) v
  cell_id : ∀ x, mem.onCell id x = x
  cell_comp : ∀ s t x, mem.onCell s (mem.onCell t x) = mem.onCell (s ∘ t) x
  rest_id : ∀ x, mem.onRest id x = x
  waiting_id : ∀ g, mem.onWaiting id g = g
  undefined : ∀ s, mem.onValue s M.undefined = M.undefined
  parts : ∀ s v, M.parts (mem.onValue s v) = (M.parts v).map (mem.onValue s)
  /-- A question about values doesn't depend on where the objects are. -/
  answer : ∀ {S : mem.Ref → Prop} {s vs} (a : M.Ask), Apart s S → (∀ v ∈ vs, Only mem.onValue S v) → M.answer a (vs.map (mem.onValue s)) = M.answer a vs
  -- the world that an instruction has with it
  world_start : ∀ op vs w, mem.world (M.start op vs w) = w
  world_back : ∀ g e w, mem.world (M.back g e w) = w
  -- objects stay there
  step_has : ∀ {g w r}, (M.step g).world? mem = some w → mem.Has (mem.world g) r → mem.Has w r
  needs_has : ∀ {g k x g' r}, M.step g = .needs k → k x = some g' → mem.Has (mem.world g) r → mem.Has (mem.world g') r
  -- nobody has an object that isn't there
  start_whole : ∀ {op vs w}, mem.Whole w → (∀ v ∈ vs, Only mem.onValue (mem.Has w) v) → F.whole (M.start op vs w)
  next_whole : ∀ {g g'}, F.whole g → M.step g = .next g' → F.whole g'
  needs_whole : ∀ {g k x g'}, F.whole g → M.step g = .needs k → k x = some g' → F.whole g'
  calls_whole : ∀ {g f vs w}, F.whole g → M.step g = .calls f vs w → mem.Whole w ∧ (∀ v ∈ vs, Only mem.onValue (mem.Has w) v) ∧ Only mem.onWaiting (mem.Has w) g
  ends_whole : ∀ {g e w}, F.whole g → M.step g = .ends e w → mem.Whole w ∧ Only mem.onValue (mem.Has w) e.val
  back_whole : ∀ {g e w}, Only mem.onWaiting (mem.Has w) g → mem.Whole w → Only mem.onValue (mem.Has w) e.val → F.whole (M.back g e w)
  -- the same instruction in two worlds
  sees_more : ∀ {V V' : mem.Ref → Prop} {g}, (∀ r, V r → V' r) → F.sees V g → F.sees V' g
  start : ∀ {s V u w vs} (op : M.Op), F.Fits s V u w → Apart s (mem.Has u) → mem.Whole u → (∀ v ∈ vs, Only mem.onValue (mem.Has u) v) →
    F.going s V (M.start op vs u) (M.start op (vs.map (mem.onValue s)) w)
  step : ∀ {s V g h}, F.going s V g h → F.sees V g → F.whole g → Apart s (mem.Has (mem.world g)) → F.Steps s V g h (M.step g) (M.step h)
  back : ∀ {s V u w g h e}, F.waiting s g h → F.Fits s V u w → Apart s (mem.Has u) → mem.Whole u → Only mem.onWaiting (mem.Has u) g → Only mem.onValue (mem.Has u) e.val →
    F.going s V (M.back g e u) (M.back h (e.map (mem.onValue s)) w)
  waiting_later : ∀ {s s' g h} {S : mem.Ref → Prop}, F.waiting s g h → Only mem.onWaiting S g → (∀ r, S r → s' r = s r) → F.waiting s' g h

/-- What two worlds being alike has to do with their objects. The first one can have garbage that the second one doesn't have. -/
structure Likeness.Sweeps (L : Likeness M) (mem : Memory M) : Prop where
  /-- More garbage makes no difference. -/
  garbage : ∀ {m u u' w}, L.world m u w → mem.Whole u → (∀ r, mem.Has u r → mem.cell u' r = mem.cell u r) → mem.rest u' = mem.rest u → ∃ n, L.later m n ∧ L.world n u' w
  /-- Only one value of the first world is like one of the second. -/
  one : ∀ {m v v' w}, L.value m v w → L.value m v' w → v = v'

/-! ## What follows from them -/

namespace Only

variable {Ref X : Type} {on : (Ref → Ref) → X → X} {S T : Ref → Prop} {x : X}

theorem mono (h : Only on S x) (hs : ∀ r, S r → T r) : Only on T x := fun s t hst => h s t fun r hr => hst r (hs r hr)

theorem same (h : Only on S x) (hid : ∀ x, on id x = x) {s : Ref → Ref} (hs : ∀ r, S r → s r = r) : on s x = x := (h s id hs).trans (hid x)

end Only

namespace Footing.Lawful

variable {F : Footing mem} (hF : F.Lawful)
include hF

theorem undefined_only (S : mem.Ref → Prop) : Only mem.onValue S M.undefined := fun s t _ => (hF.undefined s).trans (hF.undefined t).symm

theorem parts_only {S : mem.Ref → Prop} {v : M.Value} (h : Only mem.onValue S v) : ∀ u ∈ M.parts v, Only mem.onValue S u := fun u hu s t hst => by
  have := congrArg M.parts (h s t hst)
  rw [hF.parts, hF.parts] at this
  exact List.map_inj_left.1 this u hu

/-- What is replaced by a replacement has only objects that are replaced by it. -/
theorem value_image {S T : mem.Ref → Prop} {s : mem.Ref → mem.Ref} {v : M.Value} (h : Only mem.onValue S v) (hs : ∀ r, S r → T (s r)) : Only mem.onValue T (mem.onValue s v) :=
  fun t t' htt => by rw [hF.value_comp, hF.value_comp]; exact h _ _ fun r hr => htt _ (hs r hr)

end Footing.Lawful

end

end ReactCompiler
