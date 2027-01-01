import Facts.Filling
import Facts.Memory.Objects
import ReactCompiler.Core

/-!
# From one world to another that is the same

A `Link` between two things is a filling that puts the objects of the one where they are in the other. Two things that nobody can tell apart are connected by a chain of links, in both
directions. What such a chain says about single objects is a `Match`: which object of the one is which of the other.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

/-- All the objects of something are elsewhere. One of the two things has them where the other one says, and maybe more in its store. -/
structure Link (M : Model) where
  to : Filling M.toSorts
  pure : to.Pure
  /-- Whether `to` leads from the first one to the second one, or the other way round. -/
  isForward : Bool

/-- `R F a b` says that `b` is `a` with its objects where `F` says. -/
def Link.Joins {M : Model} {α : Type} (R : Filling M.toSorts → α → α → Prop) (l : Link M) (a b : α) : Prop := match l.isForward with
  | true => R l.to a b
  | false => R l.to b a

/-- From one thing to another one that nobody can tell from it, in some steps. -/
def Chain {M : Model} {α : Type} (R : Filling M.toSorts → α → α → Prop) : List (Link M) → α → α → Prop
  | [], a, b => a = b
  | l :: ls, a, c => ∃ b, l.Joins R a b ∧ Chain R ls b c

section
variable {M : Model} {α β : Type} {R : Filling M.toSorts → α → α → Prop} {Q : Filling M.toSorts → β → β → Prop}

theorem Chain.map {f : α → β} (h : ∀ F, F.Pure → ∀ a b, R F a b → Q F (f a) (f b)) : ∀ {m a b}, Chain R m a b → Chain Q m (f a) (f b)
  | [], _, _, e => congrArg f e
  | ⟨F, hF, d⟩ :: _, _, _, ⟨b, hb, hc⟩ => ⟨f b, by cases d <;> exact h F hF _ _ hb, hc.map h⟩

/-- Two things at once. -/
theorem Chain.and : ∀ {m} {a a' : α} {b b' : β}, Chain R m a a' → Chain Q m b b' → Chain (fun F (p q : α × β) => R F p.1 q.1 ∧ Q F p.2 q.2) m (a, b) (a', b')
  | [], _, _, _, _, e, e' => by cases e; cases e'; rfl
  | ⟨_, _, d⟩ :: _, _, _, _, _, ⟨x, hx, hs⟩, ⟨y, hy, hs'⟩ => ⟨(x, y), by cases d <;> exact ⟨hx, hy⟩, hs.and hs'⟩

theorem Chain.append : ∀ {m n} {a b c : α}, Chain R m a b → Chain R n b c → Chain R (m ++ n) a c
  | [], _, _, _, _, e, h => by cases e; exact h
  | _ :: _, _, _, _, _, ⟨x, hx, hs⟩, h => ⟨x, hx, hs.append h⟩

end

/-! ## Single objects along a chain -/

section
variable {M : Model}

/-- The same thing with its objects where `F` says. -/
def Moves {X : Type} [Holds X] (F : Filling M.toSorts) (x y : X) : Prop := y = Holds.on F.addr x

/-- Where an object is at the other end. -/
def Along (c : List (Link M)) : Ref → Ref → Prop := Chain (fun F a b => b = F.addr a) c

theorem along_eq : ∀ {c : List (Link M)} {a b b' : Ref}, Along c a b → Along c a b' → b = b'
  | [], _, _, _, e, e' => e.symm.trans e'
  | ⟨F, _, true⟩ :: _, _, _, _, ⟨x, hx, h⟩, ⟨y, hy, h'⟩ => by
    have hx : x = _ := hx
    have hy : y = _ := hy
    subst hx; subst hy; exact along_eq h h'
  | ⟨F, hF, false⟩ :: _, _, _, _, ⟨x, hx, h⟩, ⟨y, hy, h'⟩ => by
    cases F.addr_alone (hF.shared y) (Eq.trans (Eq.symm hx) hy : F.addr x = F.addr y); exact along_eq h h'

/-- Two objects stay two. -/
theorem along_apart : ∀ {c : List (Link M)} {a a' b : Ref}, Along c a b → Along c a' b → a = a'
  | [], _, _, _, e, e' => Eq.trans e e'.symm
  | ⟨F, hF, true⟩ :: _, _, _, _, ⟨x, hx, h⟩, ⟨y, hy, h'⟩ => by
    cases along_apart h h'; exact F.addr_alone (hF.shared _) (Eq.trans (Eq.symm hx) hy)
  | ⟨F, _, false⟩ :: _, _, _, _, ⟨x, hx, h⟩, ⟨y, hy, h'⟩ => by
    cases along_apart h h'; exact Eq.trans hx (Eq.symm hy)

open Classical in
/-- Where an object was before it was moved. -/
noncomputable def before {S : Sorts} (F : Filling S) (r : Ref) : Ref := if h : ∃ a, F.addr a = r then h.choose else r

theorem before_addr {S : Sorts} {F : Filling S} (hF : F.Pure) (a : Ref) : before F (F.addr a) = a := by
  unfold before
  rw [dite_eq_left ⟨a, rfl⟩]
  exact F.addr_alone (hF.shared a) (Exists.choose_spec (⟨a, rfl⟩ : ∃ b, F.addr b = F.addr a))

/-- What a chain says about a thing is what it says about the objects in it. -/
theorem chain_on {X : Type} [Holds X] : ∀ {c : List (Link M)} {x z : X}, Chain Moves c x z ↔ ∃ f, (∀ r ∈ Holds.refs x, Along c r (f r)) ∧ z = Holds.on f x
  | [], x, z => ⟨fun e => ⟨id, fun _ _ => rfl, by rw [Holds.on_id]; exact Eq.symm e⟩, fun ⟨f, h, e⟩ => by rw [e]; exact (Holds.on_same fun r hr => (h r hr).symm).symm⟩
  | ⟨F, hF, true⟩ :: c, x, z => by
    constructor
    · rintro ⟨y, hy, h⟩
      have hy : y = Holds.on F.addr x := hy
      subst hy
      obtain ⟨f, hf, e⟩ := chain_on.1 h
      exact ⟨f ∘ F.addr, fun r hr => ⟨F.addr r, rfl, hf _ (Holds.mem_on.2 ⟨r, hr, rfl⟩)⟩, by rw [e, Holds.on_on]⟩
    · rintro ⟨f, hf, e⟩
      refine ⟨Holds.on F.addr x, rfl, chain_on.2 ⟨f ∘ before F, fun t ht => ?_, ?_⟩⟩
      · obtain ⟨r, hr, rfl⟩ := Holds.mem_on.1 ht
        obtain ⟨b, hb, h⟩ := hf r hr
        have hb : b = F.addr r := hb
        subst hb
        show Along c (F.addr r) (f (before F (F.addr r)))
        rw [before_addr hF]; exact h
      · rw [e, Holds.on_on]
        exact Holds.on_congr fun r _ => by simp only [Function.comp, before_addr hF]
  | ⟨F, hF, false⟩ :: c, x, z => by
    constructor
    · rintro ⟨y, hy, h⟩
      have hy : x = Holds.on F.addr y := hy
      subst hy
      obtain ⟨f, hf, e⟩ := chain_on.1 h
      refine ⟨f ∘ before F, fun t ht => ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Holds.mem_on.1 ht
        exact ⟨r, rfl, by show Along c r (f (before F (F.addr r))); rw [before_addr hF]; exact hf r hr⟩
      · rw [e, Holds.on_on]
        exact Holds.on_congr fun r _ => by simp only [Function.comp, before_addr hF]
    · rintro ⟨f, hf, e⟩
      have back : ∀ r ∈ Holds.refs x, F.addr (before F r) = r := fun r hr => by
        obtain ⟨b, hb, _⟩ := hf r hr
        have hb : r = F.addr b := hb
        rw [hb, before_addr hF]
      refine ⟨Holds.on (before F) x, ?_, chain_on.2 ⟨f ∘ F.addr, fun t ht => ?_, ?_⟩⟩
      · show x = Holds.on F.addr (Holds.on (before F) x)
        rw [Holds.on_on]; exact (Holds.on_same back).symm
      · obtain ⟨r, hr, rfl⟩ := Holds.mem_on.1 ht
        obtain ⟨b, hb, h⟩ := hf r hr
        have hb : r = F.addr b := hb
        subst hb
        show Along c (before F (F.addr b)) (f (F.addr (before F (F.addr b))))
        rw [before_addr hF]; exact h
      · rw [e, Holds.on_on]
        exact Holds.on_congr fun r hr => by rw [Function.comp, Function.comp, back r hr]

end

/-! ## Matches -/

/-- Which object of the one world is which of the other. -/
structure Match where
  /-- These are in both. -/
  has : Ref → Prop
  to : Ref → Ref
  apart : ∀ {r t}, has r → has t → to r = to t → r = t

/-- `n` says the same as `m`, and maybe more. -/
def Match.Less (m n : Match) : Prop := ∀ r, m.has r → n.has r ∧ n.to r = m.to r

/-- The same thing in both worlds. -/
def Alike (m : Match) {X : Type} [Holds X] (x y : X) : Prop := (∀ r ∈ Holds.refs x, m.has r) ∧ y = Holds.on m.to x

namespace Match

theorem Less.refl (m : Match) : m.Less m := fun _ h => ⟨h, rfl⟩
theorem Less.trans {m n o : Match} (h : m.Less n) (h' : n.Less o) : m.Less o := fun r hr => ⟨(h' r (h r hr).1).1, (h' r (h r hr).1).2.trans (h r hr).2⟩

/-- Nothing is known. -/
def nothing : Match := ⟨fun _ => False, id, fun h => h.elim⟩

/-- Every object is itself. -/
def all : Match := ⟨fun _ => True, id, fun _ _ h => h⟩

/-- First by the one, then by the other. -/
def comp (m n : Match) : Match where
  has r := m.has r ∧ n.has (m.to r)
  to r := n.to (m.to r)
  apart h h' e := m.apart h.1 h'.1 (n.apart h.2 h'.2 e)

/-- A chain agrees with a match. -/
def Keeps {M : Model} (m : Match) (c : List (Link M)) : Prop := ∀ r, m.has r → Along c r (m.to r)

open Classical in
/-- What a chain says about the objects of `T`. -/
noncomputable def of {M : Model} (c : List (Link M)) (T : Ref → Prop) : Match where
  has r := T r ∧ ∃ t, Along c r t
  to r := if h : ∃ t, Along c r t then h.choose else r
  apart {r t} h h' e := by
    rw [dite_eq_left h.2, dite_eq_left h'.2] at e
    exact along_apart (e ▸ h.2.choose_spec) h'.2.choose_spec

variable {M : Model} {c c' : List (Link M)} {T : Ref → Prop} {m n : Match}

theorem of_to {r t : Ref} (h : Along c r t) : (of c T).to r = t := by
  unfold of
  simp only
  rw [dite_eq_left ⟨t, h⟩]
  exact along_eq (Exists.choose_spec _) h

theorem of_keeps : (of c T).Keeps c := fun r ⟨_, t, h⟩ => by rw [of_to h]; exact h

theorem less_of (h : m.Keeps c) (hT : ∀ r, m.has r → T r) : m.Less (of c T) := fun r hr => ⟨⟨hT r hr, _, h r hr⟩, of_to (h r hr)⟩

theorem Keeps.comp (h : m.Keeps c) (h' : n.Keeps c') : (m.comp n).Keeps (c ++ c') := fun r hr => (h r hr.1).append (h' _ hr.2)

theorem Keeps.all : Match.all.Keeps ([] : List (Link M)) := fun _ _ => rfl

end Match

section
variable {X : Type} [Holds X] {m n : Match} {x y z : X}

theorem Alike.later (h : Alike m x y) (hn : m.Less n) : Alike n x y := ⟨fun r hr => (hn r (h.1 r hr)).1, h.2.trans (Holds.on_congr fun r hr => ((hn r (h.1 r hr)).2).symm)⟩

theorem Alike.comp (h : Alike m x y) (h' : Alike n y z) : Alike (m.comp n) x z := by
  refine ⟨fun r hr => ⟨h.1 r hr, h'.1 _ ?_⟩, ?_⟩
  · rw [h.2]; exact Holds.mem_on.2 ⟨r, hr, rfl⟩
  · rw [h'.2, h.2, Holds.on_on]; rfl

theorem Alike.all (x : X) : Alike Match.all x x := ⟨fun _ _ => trivial, (Holds.on_id x).symm⟩

/-- Only one thing of the first world is like one of the second. -/
theorem Alike.one (h : Alike m x z) (h' : Alike m y z) : x = y := by
  have e : Holds.on m.to x = Holds.on m.to y := h.2.symm.trans h'.2
  -- Where an object is taken back to.
  have hb : ∃ f : Ref → Ref, ∀ r, m.has r → f (m.to r) = r := by
    classical
    refine ⟨fun t => if h : ∃ r, m.has r ∧ m.to r = t then h.choose else t, fun r hr => ?_⟩
    have hh : ∃ a, m.has a ∧ m.to a = m.to r := ⟨r, hr, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left hh]
    exact m.apart hh.choose_spec.1 hr hh.choose_spec.2
  obtain ⟨f, hf⟩ := hb
  have := congrArg (Holds.on f) e
  have same {w : X} (hw : ∀ r ∈ Holds.refs w, m.has r) : Holds.on (f ∘ m.to) w = w := Holds.on_same fun r hr => hf r (hw r hr)
  rw [Holds.on_on, Holds.on_on, same h.1, same h'.1] at this
  exact this

theorem chain_of_alike {M : Model} {c : List (Link M)} (h : Alike m x y) (hc : m.Keeps c) : Chain Moves c x y := chain_on.2 ⟨m.to, fun r hr => hc r (h.1 r hr), h.2⟩

theorem alike_of_chain {M : Model} {c : List (Link M)} {T : Ref → Prop} (h : Chain Moves c x y) (hT : ∀ r ∈ Holds.refs x, T r) : Alike (.of c T) x y := by
  obtain ⟨f, hf, e⟩ := chain_on.1 h
  exact ⟨fun r hr => ⟨hT r hr, f r, hf r hr⟩, by rw [e]; exact Holds.on_congr fun r hr => (Match.of_to (hf r hr)).symm⟩

theorem alike_list {xs ys : List X} : Alike m xs ys ↔ Pairs (Alike m) xs ys := by
  constructor
  · rintro ⟨h, rfl⟩
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons ⟨fun r hr => h r (List.mem_append_left _ hr), rfl⟩ (ih fun r hr => h r (List.mem_append_right _ hr))
  · intro h
    induction h with
    | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, rfl⟩
    | cons h _ ih => exact ⟨fun r hr => (List.mem_append.1 hr).elim (h.1 r) (ih.1 r), by rw [h.2, ih.2]; rfl⟩

end

end ReactCompiler.Code
