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

/-- This object is in it. -/
def Occurs {Ref X : Type} (on : (Ref → Ref) → X → X) (x : X) (r : Ref) : Prop := ¬Only on (· ≠ r) x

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

/-- There is no way out of these objects: each of them has only these in it, and so has all there is beside the objects. -/
structure Closed (S : mem.Ref → Prop) (w : M.World) : Prop where
  cells : ∀ {r x}, S r → mem.cell w r = some x → Only mem.onCell S x
  rest : Only mem.onRest S (mem.rest w)

end Memory

/-- These objects, and the new ones. -/
def with_ (mem : Memory M) (V : mem.Ref → Prop) (u u' : M.World) : mem.Ref → Prop := fun r => V r ∨ mem.New u u' r

/-- From `w` to `w'` somebody went who had only these objects: now there is no way out of these and the new ones, and all others are as they were. -/
structure Memory.Stays (mem : Memory M) (S : mem.Ref → Prop) (w w' : M.World) : Prop where
  closed : mem.Closed (with_ mem S w w') w'
  others : ∀ r, mem.Has w r → ¬S r → mem.cell w' r = mem.cell w r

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
  /-- It has only these objects, apart from what is in the world that it has with it. -/
  holds : (mem.Ref → Prop) → M.Going → Prop
  /-- Whoever knows only these objects can make the next step. -/
  sees : (mem.Ref → Prop) → M.Going → Prop
  /-- To the instructions of a block there is no difference in who is running, when an object of the first one is where `s` says in the second one. -/
  meets : (mem.Ref → mem.Ref) → mem.Rest → mem.Rest → Prop
  /-- The same instruction, in two worlds where these objects are the same. `s` says where an object of the first one is in the second one. -/
  going : (mem.Ref → mem.Ref) → (mem.Ref → Prop) → M.Going → M.Going → Prop
  /-- The same while both wait for a function. -/
  waiting : (mem.Ref → mem.Ref) → M.Going → M.Going → Prop

section
variable {mem : Memory M}

/-- Two worlds that are the same as far as these objects go. -/
structure Footing.Fits (F : Footing mem) (s : mem.Ref → mem.Ref) (V : mem.Ref → Prop) (u w : M.World) : Prop where
  cells : ∀ r, V r → mem.cell w (s r) = (mem.cell u r).map (mem.onCell s)
  rest : F.meets s (mem.rest u) (mem.rest w)

/-- After a step from `u` to `u'`, and the same one from `w` to `w'`: where the new objects are, and what hasn't changed in the second world. -/
structure Extends (s s' : mem.Ref → mem.Ref) (V : mem.Ref → Prop) (u u' w w' : M.World) : Prop where
  same : ∀ r, mem.Has u r → s' r = s r
  new : ∀ r, mem.New u u' r → mem.New w w' (s' r)
  all : ∀ r, mem.New w w' r → ∃ t, mem.New u u' t ∧ s' t = r
  apart : Apart s' (mem.Has u')
  /-- An object that it doesn't know stays as it is. -/
  still : ∀ r, mem.Has w r → (∀ t, V t → s t ≠ r) → mem.cell w' r = mem.cell w r

/-- `s` says for each object of the first world which one of the second it is, and never the same for two. -/
structure Places (mem : Memory M) (s : mem.Ref → mem.Ref) (u w : M.World) : Prop where
  apart : Apart s (mem.Has u)
  there : ∀ r, mem.Has u r → mem.Has w (s r)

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

/-- It has no object that isn't there. -/
def Footing.whole (F : Footing mem) (g : M.Going) : Prop := F.holds (mem.Has (mem.world g)) g ∧ mem.Whole (mem.world g)

/-- The laws. -/
structure Footing.Lawful (F : Footing mem) : Prop where
  -- what comes of something when objects are replaced
  value_id : ∀ v, mem.onValue id v = v
  value_comp : ∀ s t v, mem.onValue s (mem.onValue t v) = mem.onValue (s ∘ t) v
  cell_id : ∀ x, mem.onCell id x = x
  cell_comp : ∀ s t x, mem.onCell s (mem.onCell t x) = mem.onCell (s ∘ t) x
  rest_id : ∀ x, mem.onRest id x = x
  waiting_id : ∀ g, mem.onWaiting id g = g
  waiting_comp : ∀ s t g, mem.onWaiting s (mem.onWaiting t g) = mem.onWaiting (s ∘ t) g
  /-- What is in something are single objects. -/
  value_only : ∀ v, Only mem.onValue (Occurs mem.onValue v) v
  cell_only : ∀ x, Only mem.onCell (Occurs mem.onCell x) x
  /-- An object that is in something still is when objects are replaced, where it is then. -/
  value_occurs : ∀ {s v r}, Occurs mem.onValue v r → Occurs mem.onValue (mem.onValue s v) (s r)
  cell_occurs : ∀ {s x r}, Occurs mem.onCell x r → Occurs mem.onCell (mem.onCell s x) (s r)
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
  -- nobody gets an object that he can't get to
  holds_more : ∀ {S S' : mem.Ref → Prop} {g}, (∀ r, S r → S' r) → F.holds S g → F.holds S' g
  sees_holds : ∀ {V S : mem.Ref → Prop} {g}, F.sees V g → F.holds S g → mem.Closed S (mem.world g) → F.sees (fun r => V r ∧ S r) g
  start_holds : ∀ {S : mem.Ref → Prop} {vs w} (op : M.Op), mem.Closed S w → (∀ v ∈ vs, Only mem.onValue S v) → F.holds S (M.start op vs w)
  next_holds : ∀ {S : mem.Ref → Prop} {g g'}, F.holds S g → mem.Closed S (mem.world g) → M.step g = .next g' →
    F.holds (with_ mem S (mem.world g) (mem.world g')) g' ∧ mem.Stays S (mem.world g) (mem.world g')
  needs_holds : ∀ {S : mem.Ref → Prop} {g k x g'}, F.holds S g → mem.Closed S (mem.world g) → M.step g = .needs k → k x = some g' →
    F.holds (with_ mem S (mem.world g) (mem.world g')) g' ∧ mem.Stays S (mem.world g) (mem.world g')
  calls_holds : ∀ {S : mem.Ref → Prop} {g f vs w}, F.holds S g → mem.Closed S (mem.world g) → M.step g = .calls f vs w →
    (∀ v ∈ vs, Only mem.onValue (with_ mem S (mem.world g) w) v) ∧ Only mem.onWaiting (with_ mem S (mem.world g) w) g ∧ mem.Stays S (mem.world g) w
  ends_holds : ∀ {S : mem.Ref → Prop} {g e w}, F.holds S g → mem.Closed S (mem.world g) → M.step g = .ends e w →
    Only mem.onValue (with_ mem S (mem.world g) w) e.val ∧ mem.Stays S (mem.world g) w
  back_holds : ∀ {S : mem.Ref → Prop} {g e w}, Only mem.onWaiting S g → mem.Closed S w → Only mem.onValue S e.val → F.holds S (M.back g e w)
  -- the same instruction in two worlds
  sees_more : ∀ {V V' : mem.Ref → Prop} {g}, (∀ r, V r → V' r) → F.sees V g → F.sees V' g
  start : ∀ {s V u w vs} (op : M.Op), F.Fits s V u w → Places mem s u w → mem.Whole u → (∀ v ∈ vs, Only mem.onValue (mem.Has u) v) →
    F.going s V (M.start op vs u) (M.start op (vs.map (mem.onValue s)) w)
  step : ∀ {s V g h}, F.going s V g h → F.sees V g → F.whole g → Places mem s (mem.world g) (mem.world h) → F.Steps s V g h (M.step g) (M.step h)
  back : ∀ {s V u w g h e}, F.waiting s g h → F.Fits s V u w → Places mem s u w → mem.Whole u → Only mem.onWaiting (mem.Has u) g → Only mem.onValue (mem.Has u) e.val →
    F.going s V (M.back g e u) (M.back h (e.map (mem.onValue s)) w)
  waiting_later : ∀ {s s' g h} {S : mem.Ref → Prop}, F.waiting s g h → Only mem.onWaiting S g → (∀ r, S r → s' r = s r) → F.waiting s' g h
  going_self : ∀ V g, F.going id V g g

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

open Classical in
/-- Only these, and only those. -/
theorem both (h : Only on S x) (h' : Only on T x) : Only on (fun r => S r ∧ T r) x := fun s t hst => by
  refine (h s (fun r => if S r then s r else t r) fun r hr => (ite_eq_left hr).symm).trans (h' _ t fun r hr => ?_)
  by_cases hs : S r
  · exact (ite_eq_left hs).trans (hst r ⟨hs, hr⟩)
  · exact ite_eq_right hs

theorem occurs (h : Only on S x) {r : Ref} (hr : Occurs on x r) : S r := Classical.byContradiction fun hn => hr (h.mono fun _ ht e => hn (e ▸ ht))

theorem same (h : Only on S x) (hid : ∀ x, on id x = x) {s : Ref → Ref} (hs : ∀ r, S r → s r = r) : on s x = x := (h s id hs).trans (hid x)

end Only

theorem Memory.Whole.closed {w : M.World} (h : mem.Whole w) : mem.Closed (mem.Has w) w := ⟨fun _ hx => h.cells hx, h.rest⟩

theorem Memory.Closed.whole {w : M.World} (h : mem.Closed (mem.Has w) w) : mem.Whole w := ⟨fun hx => h.cells (fun hn => by rw [hx] at hn; cases hn) hx, h.rest⟩

/-- All that was there and all that is new is all there is. -/
theorem with_has {w w' : M.World} (h : ∀ r, mem.Has w r → mem.Has w' r) : with_ mem (mem.Has w) w w' = mem.Has w' :=
  funext fun r => propext ⟨fun hr => hr.elim (h r) And.right, fun hr => (Classical.em (mem.Has w r)).imp_right fun hn => ⟨hn, hr⟩⟩

namespace Footing.Lawful

variable {F : Footing mem} (hF : F.Lawful)
include hF

theorem start_whole {op : M.Op} {vs : List M.Value} {w : M.World} (hw : mem.Whole w) (hvs : ∀ v ∈ vs, Only mem.onValue (mem.Has w) v) : F.whole (M.start op vs w) := by
  unfold Footing.whole
  rw [hF.world_start]
  exact ⟨hF.start_holds op hw.closed hvs, hw⟩

theorem next_whole {g g' : M.Going} (h : F.whole g) (hs : M.step g = .next g') : F.whole g' := by
  obtain ⟨h₁, h₂⟩ := hF.next_holds h.1 h.2.closed hs
  have := h₂.closed
  rw [with_has fun r => hF.step_has (by rw [hs]; rfl)] at h₁ this
  exact ⟨h₁, this.whole⟩

theorem needs_whole {g g' : M.Going} {k : M.Choice → Option M.Going} {x : M.Choice} (h : F.whole g) (hs : M.step g = .needs k) (hx : k x = some g') : F.whole g' := by
  obtain ⟨h₁, h₂⟩ := hF.needs_holds h.1 h.2.closed hs hx
  have := h₂.closed
  rw [with_has fun r => hF.needs_has hs hx] at h₁ this
  exact ⟨h₁, this.whole⟩

theorem calls_whole {g : M.Going} {f : M.Fn} {vs : List M.Value} {w : M.World} (h : F.whole g) (hs : M.step g = .calls f vs w) :
    mem.Whole w ∧ (∀ v ∈ vs, Only mem.onValue (mem.Has w) v) ∧ Only mem.onWaiting (mem.Has w) g := by
  obtain ⟨h₁, h₂, h₃⟩ := hF.calls_holds h.1 h.2.closed hs
  have := h₃.closed
  rw [with_has fun r => hF.step_has (by rw [hs]; rfl)] at h₁ h₂ this
  exact ⟨this.whole, h₁, h₂⟩

theorem ends_whole {g : M.Going} {e : End M.Value} {w : M.World} (h : F.whole g) (hs : M.step g = .ends e w) : mem.Whole w ∧ Only mem.onValue (mem.Has w) e.val := by
  obtain ⟨h₁, h₂⟩ := hF.ends_holds h.1 h.2.closed hs
  have := h₂.closed
  rw [with_has fun r => hF.step_has (by rw [hs]; rfl)] at h₁ this
  exact ⟨this.whole, h₁⟩

theorem back_whole {g : M.Going} {e : End M.Value} {w : M.World} (hg : Only mem.onWaiting (mem.Has w) g) (hw : mem.Whole w) (he : Only mem.onValue (mem.Has w) e.val) :
    F.whole (M.back g e w) := by
  unfold Footing.whole
  rw [hF.world_back]
  exact ⟨hF.back_holds hg hw.closed he, hw⟩

/-- Whoever changes an object sees it. -/
theorem changed_seen {V : mem.Ref → Prop} {g : M.Going} (hs : F.sees V g) (hw : F.whole g) {w : M.World} (h : (M.step g).world? mem = some w) {r : mem.Ref}
    (hr : mem.Has (mem.world g) r) (hne : mem.cell w r ≠ mem.cell (mem.world g) r) : V r := Classical.byContradiction fun hv => by
  have hst := hF.step (hF.going_self V g) hs hw ⟨fun _ _ _ _ h => h, fun _ h => h⟩
  have still : ∀ t, V t → id t ≠ r := fun t ht e => hv (e ▸ ht)
  have key : ∀ {p q}, F.Steps id V g g p q → q = p → p.world? mem = some w → False := fun hst hq h => by
    cases hst with
    | next he => cases hq; cases h; exact hne (he.still r hr still)
    | needs | stops => cases h
    | calls he => injection hq with _ _ hq; cases h; exact hne (hq ▸ he.still r hr still)
    | ends he => injection hq with _ hq; cases h; exact hne (hq ▸ he.still r hr still)
  exact key hst rfl h

theorem undefined_only (S : mem.Ref → Prop) : Only mem.onValue S M.undefined := fun s t _ => (hF.undefined s).trans (hF.undefined t).symm

theorem parts_only {S : mem.Ref → Prop} {v : M.Value} (h : Only mem.onValue S v) : ∀ u ∈ M.parts v, Only mem.onValue S u := fun u hu s t hst => by
  have := congrArg M.parts (h s t hst)
  rw [hF.parts, hF.parts] at this
  exact List.map_inj_left.1 this u hu

/-- What is replaced by a replacement has only objects that are replaced by it. -/
theorem value_image {S T : mem.Ref → Prop} {s : mem.Ref → mem.Ref} {v : M.Value} (h : Only mem.onValue S v) (hs : ∀ r, S r → T (s r)) : Only mem.onValue T (mem.onValue s v) :=
  fun t t' htt => by rw [hF.value_comp, hF.value_comp]; exact h _ _ fun r hr => htt _ (hs r hr)

theorem waiting_image {S T : mem.Ref → Prop} {s : mem.Ref → mem.Ref} {g : M.Going} (h : Only mem.onWaiting S g) (hs : ∀ r, S r → T (s r)) : Only mem.onWaiting T (mem.onWaiting s g) :=
  fun t t' htt => by rw [hF.waiting_comp, hF.waiting_comp]; exact h _ _ fun r hr => htt _ (hs r hr)

end Footing.Lawful

end

end ReactCompiler
