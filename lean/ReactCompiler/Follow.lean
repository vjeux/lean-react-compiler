import ReactCompiler.Safe

/-!
# How one program follows another

To show that the first of two programs can do whatever the second one does, one says which states of theirs go together, and shows that every step of the second one leads to states
that go together again, when the first one does some steps (`Covers.of_states`).

A pass that changes only where a function goes and what its variables are needs less. It says which *places* of a function go together (`Follows`). That gives both: the two programs are
the same (`Follows.same`), and they still are when objects are reused (`Follows.covers`). For the second the places have to go together also when objects in their variables are
replaced.
-/

namespace ReactCompiler

variable {M : Meaning}

/-! ## States that go together -/

namespace Runs

variable {R : Runs M}

/-- Some steps, or none. -/
inductive Star (R : Runs M) : R.State → R.State → Prop where
  | here {s} : R.Star s s
  | next {s t u} (h : R.next s t) (hr : R.Star t u) : R.Star s u

/-- At least one step. -/
def Plus (R : Runs M) (s u : R.State) : Prop := ∃ t, R.next s t ∧ R.Star t u

/-- After some steps nothing is known. -/
def MayStop (R : Runs M) (s : R.State) : Prop := ∃ t, R.Star s t ∧ R.stops t

theorem Star.trans {s t u : R.State} (h : R.Star s t) (h' : R.Star t u) : R.Star s u := by
  induction h with
  | here => exact h'
  | next h _ ih => exact .next h (ih h')

theorem Plus.star {s t : R.State} (h : R.Plus s t) : R.Star s t := by obtain ⟨_, h, hr⟩ := h; exact .next h hr

theorem Star.plus {s t u : R.State} (h : R.Star s t) (h' : R.Plus t u) : R.Plus s u := by
  cases h with
  | here => exact h'
  | next h hr => exact ⟨_, h, hr.trans h'.star⟩

theorem Star.to {s t : R.State} (h : R.Star s t) : R.To s [] t := by
  induction h with
  | here => exact .here
  | next h _ ih => exact .next h ih

theorem Star.mayStop {s t : R.State} (h : R.Star s t) (h' : R.MayStop t) : R.MayStop s := by obtain ⟨u, hu, hs⟩ := h'; exact ⟨u, h.trans hu, hs⟩

/-- A run goes on for ever when from each of some states it comes to another one of them. -/
theorem Forever.of_states {S : R.State → Prop} (h : ∀ s, S s → ∃ t, R.Plus s t ∧ S t) {s : R.State} (hs : S s) : R.Forever s := by
  have step (x : {s // ∃ t, R.Star s t ∧ S t}) : ∃ y : {s // ∃ t, R.Star s t ∧ S t}, R.next x.1 y.1 := by
    obtain ⟨s, t, hr, ht⟩ := x
    cases hr with
    | next hn hr => exact ⟨⟨_, t, hr, ht⟩, hn⟩
    | here =>
      obtain ⟨u, ⟨v, hv, hr⟩, hu⟩ := h s ht
      exact ⟨⟨v, u, hr, hu⟩, hv⟩
  let f : Nat → {s // ∃ t, R.Star s t ∧ S t} := fun n => n.rec ⟨s, s, .here, hs⟩ fun _ x => Classical.choose (step x)
  exact ⟨fun n => (f n).1, rfl, fun n => Classical.choose_spec (step (f n))⟩

end Runs

/-- `At a b`: these states go together. Each step of the second run is followed by some of the first one, or it doesn't move and the second one has less left to do. -/
theorem Covers.of_states {L : Likeness M} {g : M.Going} {A B : Runs M} (At : A.State → B.State → Prop) (left : B.State → Nat) (start : At (A.start g) (B.start g))
    (next : ∀ {a b b'}, At a b → B.next b b' → (∃ a', A.Plus a a' ∧ At a' b') ∨ (At a b' ∧ left b' < left b) ∨ A.MayStop a)
    (shows : ∀ {a b s}, At a b → B.Shows b s → (∃ a' m s', A.Star a a' ∧ A.Shows a' s' ∧ L.Sees m s' s) ∨ A.MayStop a)
    (gets : ∀ {a b h x b'}, At a b → B.waits b h → B.gets b x b' → (∃ a₁ g' m a', A.Star a a₁ ∧ A.waits a₁ g' ∧ L.going m g' h ∧ A.gets a₁ x a' ∧ At a' b') ∨ A.MayStop a)
    (stops : ∀ {a b}, At a b → B.stops b → A.MayStop a) : Covers L g A B := by
  have unknown {t t' a} (ht : Heard L t' t) (ha : A.To (A.start g) t' a) (hs : A.MayStop a) : A.Unknown L g t := by
    obtain ⟨u, hu, hs⟩ := hs
    exact ⟨t, [], t', u, (List.append_nil t).symm, ht, by simpa using ha.trans hu.to, hs⟩
  -- along a run of the second one
  have along : ∀ {b t b'}, B.To b t b' → ∀ {t₀ t₀' a}, Heard L t₀' t₀ → A.To (A.start g) t₀' a → At a b →
      (∃ t' a', Heard L t' (t₀ ++ t) ∧ A.To (A.start g) t' a' ∧ At a' b') ∨ A.Unknown L g (t₀ ++ t) := by
    intro b t b' h
    induction h with
    | here => intro t₀ t₀' a ht ha hab; exact .inl ⟨t₀', a, by simpa using ht, ha, hab⟩
    | @next s s' t u h _ ih =>
      intro t₀ t₀' a ht ha hab
      rcases next hab h with ⟨a', hp, hab'⟩ | ⟨hab', _⟩ | hs
      · exact ih ht (by simpa using ha.trans hp.star.to) hab'
      · exact ih ht ha hab'
      · exact .inr ((unknown ht ha hs).more t)
    | @gets s h x s' t u hw hg _ ih =>
      intro t₀ t₀' a ht ha hab
      rcases gets hab hw hg with ⟨a₁, g', m, a', hr, hw', hm, hg', hab'⟩ | hs
      · have := ih (t₀ := t₀ ++ [(h, x)]) (t₀' := t₀' ++ [(g', x)]) (Pairs.append ht (.cons ⟨⟨m, hm⟩, rfl⟩ .nil)) (ha.trans (by simpa using hr.to.trans (.gets hw' hg' .here))) hab'
        simpa using this
      · exact .inr ((unknown ht ha hs).more _)
  have along {t b} (h : B.To (B.start g) t b) : (∃ t' a, Heard L t' t ∧ A.To (A.start g) t' a ∧ At a b) ∨ A.Unknown L g t := along h .nil .here start
  refine ⟨fun h hs => ?_, fun h hf => ?_, fun h hs => ?_⟩
  · rcases along h with ⟨t', a, ht, ha, hab⟩ | hu
    · rcases shows hab hs with ⟨a', m, s', hr, hs', hm⟩ | hs
      · exact .inl ⟨t', a', m, s', ht, by simpa using ha.trans hr.to, hs', hm⟩
      · exact .inr (unknown ht ha hs)
    · exact .inr hu
  · rcases along h with ⟨t', a, ht, ha, hab⟩ | hu
    · obtain ⟨f, rfl, hf⟩ := hf
      by_cases hs : ∃ a', A.Star a a' ∧ A.MayStop a'
      · obtain ⟨a', hr, hs⟩ := hs
        exact .inr (unknown ht ha (hr.mayStop hs))
      · refine .inl ⟨t', a, ht, ha, .of_states (S := fun x => A.Star a x ∧ ∃ n, At x (f n)) ?_ ⟨.here, 0, hab⟩⟩
        rintro x ⟨hr, n, hx⟩
        have : ∀ k n, left (f n) = k → At x (f n) → ∃ y, A.Plus x y ∧ A.Star a y ∧ ∃ n, At y (f n) := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro n hk hx
            rcases next hx (hf n) with ⟨y, hp, hy⟩ | ⟨hy, hl⟩ | hs'
            · exact ⟨y, hp, hr.trans hp.star, n + 1, hy⟩
            · exact ih _ (hk ▸ hl) (n + 1) rfl hy
            · exact absurd ⟨x, hr, hs'⟩ hs
        exact this _ n rfl hx
    · exact .inr hu
  · rcases along h with ⟨t', a, ht, ha, hab⟩ | hu
    · exact unknown ht ha (stops hab hs)
    · exact hu

/-! ## Programs that can do the same are the same -/

section
variable {F G : Form M} {P : Program F} {Q : Program G}

/-- Two runs of a program from the same state: one of them is the beginning of the other one, or something else came from outside. -/
theorem plain_runs {c d e : (plain P).State} {t u : List (M.Going × M.Choice)} (h : (plain P).To c t d) (h' : (plain P).To c u e) :
    (∃ v, u = t ++ v ∧ (plain P).To d v e) ∨ (∃ v, t = u ++ v ∧ (plain P).To e v d) ∨
      ∃ v g x y t' u', t = v ++ (g, x) :: t' ∧ u = v ++ (g, y) :: u' ∧ x ≠ y := by
  induction h generalizing u with
  | here => exact .inl ⟨u, rfl, h'⟩
  | @next s s' t d h hr ih =>
    have hs : step P s = .next s' := h
    cases h' with
    | here => exact .inr (.inl ⟨t, rfl, .next h hr⟩)
    | next h' hr' =>
      have hs' : step P s = _ := h'
      rw [hs] at hs'; cases hs'
      exact ih hr'
    | gets hw => obtain ⟨_, hw⟩ := hw; rw [hs] at hw; cases hw
  | @gets s g x s' t d hw hg hr ih =>
    obtain ⟨g', k, hk, hx⟩ := id hg
    obtain ⟨_, hw'⟩ := id hw
    rw [hk] at hw'; cases hw'
    cases h' with
    | here => exact .inr (.inl ⟨(g, x) :: t, rfl, .gets hw hg hr⟩)
    | next h' => have hs' : step P s = _ := h'; rw [hk] at hs'; cases hs'
    | @gets _ g₂ y s₂ u _ hw₂ hg₂ hr₂ =>
      obtain ⟨g₃, l, hl, hy⟩ := hg₂
      obtain ⟨_, hw₂⟩ := hw₂
      rw [hk] at hw₂ hl; cases hw₂; cases hl
      by_cases e : x = y
      · subst e
        rw [hx] at hy; cases hy
        rcases ih hr₂ with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩ | ⟨v, g₄, y, z, t', u', rfl, rfl, hne⟩
        · exact .inl ⟨v, rfl, hv⟩
        · exact .inr (.inl ⟨v, rfl, hv⟩)
        · exact .inr (.inr ⟨(g, x) :: v, g₄, y, z, t', u', rfl, rfl, hne⟩)
      · exact .inr (.inr ⟨[], g, x, y, t, u, rfl, rfl, e⟩)

/-- From here the run goes no further without something from outside. -/
def Rests (P : Program F) (c : Conf F) : Prop := ∀ c', step P c ≠ .next c'

/-- Two runs for which the same came, both to where they can't go further by themselves, are one. -/
theorem plain_rests {c d e : (plain P).State} {t u : List (M.Going × M.Choice)} (h : (plain P).To c t d) (h' : (plain P).To c u e) (hs : t.map Prod.snd = u.map Prod.snd)
    (hd : Rests P d) (he : Rests P e) : t = u ∧ d = e := by
  have stays {d e : (plain P).State} {v} (hr : (plain P).To d v e) (hd : Rests P d) (hv : v = []) : d = e := by
    cases hr with
    | here => rfl
    | next h => exact absurd h (hd _)
    | gets => cases hv
  rcases plain_runs h h' with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩ | ⟨v, g, x, y, t', u', rfl, rfl, hne⟩
  · have : v = [] := by
      have := congrArg List.length hs
      simp only [List.length_map, List.length_append] at this
      exact List.length_eq_zero_iff.1 (by omega)
    exact ⟨by rw [this, List.append_nil], stays hv hd this⟩
  · have : v = [] := by
      have := congrArg List.length hs
      simp only [List.length_map, List.length_append] at this
      exact List.length_eq_zero_iff.1 (by omega)
    exact ⟨by rw [this, List.append_nil], (stays hv he this).symm⟩
  · simp only [List.map_append, List.map_cons, List.append_cancel_left_eq, List.cons.injEq] at hs
    exact absurd hs.1 hne

theorem shows_to {c : Conf F} {cs : List M.Choice} {s : Seen M} (h : Shows P c cs s) : ∃ t d, t.map Prod.snd = cs ∧ (plain P).To c t d ∧ (plain P).Shows d s := by
  induction h with
  | waits h => exact ⟨[], _, rfl, .here, .waits ⟨_, h⟩⟩
  | ended h => exact ⟨[], _, rfl, .here, .ended h⟩
  | next h _ ih => obtain ⟨t, d, ht, hr, hs⟩ := ih; exact ⟨t, d, ht, .next (R := plain P) h hr, hs⟩
  | @choice c g k x c' cs s h hx _ ih =>
    obtain ⟨t, d, ht, hr, hs⟩ := ih
    exact ⟨(g, x) :: t, d, by rw [List.map_cons, ht], .gets (R := plain P) ⟨_, h⟩ ⟨_, _, h, hx⟩ hr, hs⟩

theorem to_shows {c d : (plain P).State} {t : List (M.Going × M.Choice)} {s : Seen M} (h : (plain P).To c t d) (hs : (plain P).Shows d s) : Shows P c (t.map Prod.snd) s := by
  induction h with
  | here => cases hs with
    | waits h => obtain ⟨_, h⟩ := h; exact .waits h
    | ended h => exact .ended h
  | next h _ ih => exact .next h (ih hs)
  | gets _ h _ ih => obtain ⟨_, _, h, hx⟩ := h; exact .choice h hx (ih hs)

theorem shows_rests {d : Conf F} {s : Seen M} (h : (plain P).Shows d s) : Rests P d := fun c' hn => by
  cases h with
  | waits h => obtain ⟨_, h⟩ := h; rw [h] at hn; cases hn
  | ended h => rw [show step P d = _ from h] at hn; cases hn

theorem steps_of_forever {c : (plain P).State} (h : (plain P).Forever c) : ∀ n, ∃ c', Steps P n c c' := by
  obtain ⟨f, rfl, hf⟩ := h
  have : ∀ n m, Steps P n (f m) (f (m + n)) := fun n => by
    induction n with
    | zero => exact fun m => .zero
    | succ n ih => exact fun m => .succ (hf m) (by have := ih (m + 1); rwa [Nat.add_right_comm] at this)
  exact fun n => ⟨_, this n 0⟩

theorem forever_of_steps {c : Conf F} (h : ∀ n, ∃ c', Steps P n c c') : (plain P).Forever c := by
  refine .of_states (S := fun c => ∀ n, ∃ c', Steps P n c c') (fun c h => ?_) h
  obtain ⟨_, h₁⟩ := h 1
  cases h₁ with
  | @succ _ _ c' _ hs _ =>
    refine ⟨c', ⟨c', hs, .here⟩, fun n => ?_⟩
    obtain ⟨d, h⟩ := h (n + 1)
    cases h with
    | succ hs' hr => rw [hs] at hs'; cases hs'; exact ⟨d, hr⟩

theorem forever_to {c : Conf F} {cs : List M.Choice} (h : Forever P c cs) : ∃ t d, t.map Prod.snd = cs ∧ (plain P).To c t d ∧ (plain P).Forever d := by
  induction h with
  | here h => exact ⟨[], _, rfl, .here, forever_of_steps h⟩
  | next h _ ih => obtain ⟨t, d, ht, hr, hs⟩ := ih; exact ⟨t, d, ht, .next (R := plain P) h hr, hs⟩
  | @choice c g k x c' cs h hx _ ih =>
    obtain ⟨t, d, ht, hr, hs⟩ := ih
    exact ⟨(g, x) :: t, d, by rw [List.map_cons, ht], .gets (R := plain P) ⟨_, h⟩ ⟨_, _, h, hx⟩ hr, hs⟩

theorem to_forever {c d : (plain P).State} {t : List (M.Going × M.Choice)} (h : (plain P).To c t d) (hs : (plain P).Forever d) : Forever P c (t.map Prod.snd) := by
  induction h with
  | here => exact .here (steps_of_forever hs)
  | next h _ ih => exact .next h (ih hs)
  | gets _ h _ ih => obtain ⟨_, _, h, hx⟩ := h; exact .choice h hx (ih hs)

/-- What a run comes to. -/
inductive Comes (P : Program F) (c : Conf F) (cs : List M.Choice) : Prop where
  | shows {t d s} (ht : t.map Prod.snd = cs) (h : (plain P).To c t d) (hs : (plain P).Shows d s)
  | forever {t d cs'} (ht : t.map Prod.snd ++ cs' = cs) (h : (plain P).To c t d) (hs : (plain P).Forever d)
  | stops {t d cs'} (ht : t.map Prod.snd ++ cs' = cs) (h : (plain P).To c t d) (hs : step P d = .stopped)
  /-- It ended before all of this came, or this can't come here. -/
  | over {t d s cs' x} (ht : t.map Prod.snd ++ x :: cs' = cs) (h : (plain P).To c t d) (hs : (plain P).Shows d s) (hx : ∀ d', ¬(plain P).gets d x d')

theorem comes (P : Program F) (c : Conf F) (cs : List M.Choice) : Comes P c cs := by
  -- to where it can't go further by itself, or for ever
  have rests (c : Conf F) : (plain P).Forever c ∨ ∃ d, (plain P).To c [] d ∧ Rests P d := by
    by_cases h : ∀ d, (plain P).Star c d → ∃ d', step P d = .next d'
    · refine .inl (.of_states (S := fun d => (plain P).Star c d) (fun d hd => ?_) .here)
      obtain ⟨d', h'⟩ := h d hd
      exact ⟨d', ⟨d', h', .here⟩, hd.trans (.next (R := plain P) h' .here)⟩
    · obtain ⟨d, h⟩ := Classical.not_forall.1 h
      obtain ⟨hd, h⟩ := Classical.not_imp.1 h
      exact .inr ⟨d, hd.to, fun d' h' => h ⟨d', h'⟩⟩
  induction cs generalizing c with
  | nil =>
    rcases rests c with hf | ⟨d, hr, hd⟩
    · exact .forever (t := []) (cs' := []) rfl .here hf
    · rcases plain_moves P d with ⟨d', h⟩ | ⟨s, h⟩ | h
      · exact absurd h (hd d')
      · exact .shows (t := []) rfl hr h
      · exact .stops (t := []) (cs' := []) rfl hr h
  | cons x cs ih =>
    rcases rests c with hf | ⟨d, hr, hd⟩
    · exact .forever (t := []) (cs' := x :: cs) rfl .here hf
    · rcases plain_moves P d with ⟨d', h⟩ | ⟨s, h⟩ | h
      · exact absurd h (hd d')
      · by_cases hx : ∃ d', (plain P).gets d x d'
        · obtain ⟨d', hx⟩ := hx
          obtain ⟨g, k, hk, hx'⟩ := id hx
          have first : (plain P).To c [(g, x)] d' := hr.trans (.gets (R := plain P) ⟨k, hk⟩ hx .here)
          cases ih d' with
          | shows ht h hs => exact .shows (t := (g, x) :: _) (congrArg (x :: ·) ht) (first.trans h) hs
          | forever ht h hs => exact .forever (t := (g, x) :: _) (congrArg (x :: ·) ht) (first.trans h) hs
          | stops ht h hs => exact .stops (t := (g, x) :: _) (congrArg (x :: ·) ht) (first.trans h) hs
          | over ht h hs hx => exact .over (t := (g, x) :: _) (congrArg (x :: ·) ht) (first.trans h) hs hx
        · exact .over (t := []) rfl hr h fun d' h' => hx ⟨d', h'⟩
      · exact .stops (t := []) (cs' := x :: cs) rfl hr h

theorem heard_choices {L : Likeness M} {t u : List (M.Going × M.Choice)} (h : Heard L t u) : t.map Prod.snd = u.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.2, ih]

theorem forever_stays {d e : (plain P).State} {v : List (M.Going × M.Choice)} (hd : (plain P).Forever d) (h : (plain P).To d v e) : v = [] ∧ (plain P).Forever e := by
  induction h with
  | here => exact ⟨rfl, hd⟩
  | @next s s' _ _ h _ ih =>
    obtain ⟨f, rfl, hf⟩ := hd
    have h₀ : step P (f 0) = .next (f 1) := hf 0
    rw [show step P (f 0) = _ from h] at h₀; cases h₀
    exact ih ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩
  | gets hw =>
    obtain ⟨f, rfl, hf⟩ := hd
    obtain ⟨_, hw⟩ := hw
    have h₀ : step P (f 0) = .next (f 1) := hf 0
    rw [hw] at h₀; cases h₀

theorem forever_moves {d : (plain P).State} (hd : (plain P).Forever d) : ∃ d', step P d = .next d' := by obtain ⟨f, rfl, hf⟩ := hd; exact ⟨_, hf 0⟩

/-- When the first part of what came for one run came for another one, this is where the first one came by. Where that one rests, it's the same place. -/
theorem plain_part {c d e : (plain P).State} {t u : List (M.Going × M.Choice)} {cs : List M.Choice} (h : (plain P).To c t d) (h' : (plain P).To c u e)
    (hs : u.map Prod.snd ++ cs = t.map Prod.snd) : (∃ v, t = u ++ v ∧ (plain P).To e v d) ∨ cs = [] ∧ (plain P).To d [] e := by
  rcases plain_runs h h' with ⟨v, rfl, hv⟩ | hv | ⟨v, g, x, y, t', u', rfl, rfl, hne⟩
  · rw [List.map_append, List.append_assoc] at hs
    have := List.append_eq_nil_iff.1 (List.append_cancel_left (hs.trans (List.append_nil _).symm))
    rw [List.map_eq_nil_iff.1 this.1] at hv
    exact .inr ⟨this.2, hv⟩
  · exact .inl hv
  · simp only [List.map_append, List.map_cons, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq] at hs
    exact absurd hs.1.symm hne

theorem shows_one {d : (plain P).State} {s s' : Seen M} (h : (plain P).Shows d s) (h' : (plain P).Shows d s') : s = s' := by
  cases h with
  | waits h =>
    obtain ⟨_, h⟩ := h
    cases h' with
    | waits h' => obtain ⟨_, h'⟩ := h'; rw [h] at h'; cases h'; rfl
    | ended h' => rw [show step P d = _ from h'] at h; cases h
  | ended h =>
    have h : step P d = _ := h
    cases h' with
    | waits h' => obtain ⟨_, h'⟩ := h'; rw [h] at h'; cases h'
    | ended h' => rw [show step P d = _ from h'] at h; cases h; rfl

/-- Only an instruction waits, and it says what can come. -/
theorem needs_instr {d : Conf F} {g : M.Going} {k : M.Choice → Option (Conf F)} (h : step P d = .needs g k) : ∃ l, M.step g = .needs l ∧ ∀ x, k x = none ↔ l x = none := by
  obtain ⟨now, below⟩ := d
  cases now with
  | function f p w =>
    simp only [step] at h
    split at h <;> first
      | (cases h; done)
      | (unfold goesBack at h; split at h <;> cases h)
  | instr g' =>
    simp only [step] at h
    split at h <;> first
      | (cases h; done)
      | (unfold goesBack at h; split at h <;> cases h; done)
      | (next l hl => cases h; exact ⟨l, hl, fun x => Option.map_eq_none_iff⟩)

/-- What can come to the one can come to the other. -/
theorem gets_alike {L : Likeness M} (hL : L.Lawful) {d : (plain P).State} {e : (plain Q).State} {s s' : Seen M} {m} (hs : (plain P).Shows d s) (hs' : (plain Q).Shows e s')
    (hm : L.Sees m s s') {x d'} (h : (plain P).gets d x d') : ∃ e', (plain Q).gets e x e' := by
  obtain ⟨g, k, hk, hx⟩ := h
  cases shows_one hs (.waits ⟨k, hk⟩)
  cases hm with
  | @waits _ g' hg =>
    cases hs' with
    | waits hw =>
      obtain ⟨k', hk'⟩ := hw
      obtain ⟨l, hl, hn⟩ := needs_instr hk
      obtain ⟨l', hl', hn'⟩ := needs_instr hk'
      have := hL.step hg
      rw [hl, hl'] at this
      cases this with
      | needs hk₂ =>
        cases hx' : k' x with
        | some e' => exact ⟨e', g', k', hk', hx'⟩
        | none =>
          exfalso
          have h₁ := (hn' x).1 hx'
          rcases hk₂ x with ⟨h₂, _⟩ | ⟨_, _, _, _, h₂, _⟩
          · rw [(hn x).2 h₂] at hx; cases hx
          · rw [h₁] at h₂; cases h₂

/-- spec 002 FR1: what each does with each user, the other one does. Since a run of a program as it is written can go only one way, it's enough to ask for one direction. -/
theorem Same.of_covers {L : Likeness M} (hL : L.Lawful) (h : ∀ g, Covers L g (plain P) (plain Q)) : Same L P Q := by
  intro g cs
  -- the first one doesn't come to a point where nothing is known, when it shows something, or goes on for ever
  have known {t d u cs'} (hr : (plain P).To ((plain P).start g) t d) (ht : t.map Prod.snd = cs) (hd : (∃ s, (plain P).Shows d s) ∨ (plain P).Forever d)
      (hu : u.map Prod.snd ++ cs' = cs) : ¬(plain P).Unknown L g u := by
    rintro ⟨t₁, t₂, t', a, rfl, hh, hr', ha⟩
    have ha : step P a = .stopped := ha
    have e : t'.map Prod.snd ++ (t₂.map Prod.snd ++ cs') = t.map Prod.snd := by rw [ht, ← hu, heard_choices hh, List.map_append, List.append_assoc]
    have no {d : (plain P).State} (h : step P d = .stopped) (hd : (∃ s, (plain P).Shows d s) ∨ (plain P).Forever d) : False := by
      rcases hd with ⟨s, hs⟩ | hf
      · cases hs with
        | waits hw => obtain ⟨_, hw⟩ := hw; rw [h] at hw; cases hw
        | ended he => rw [show step P d = _ from he] at h; cases h
      · obtain ⟨_, hn⟩ := forever_moves hf; rw [h] at hn; cases hn
    rcases plain_part hr hr' e with ⟨v, rfl, hv⟩ | ⟨_, hv⟩
    · cases hv with
      | here => exact no ha hd
      | next hn => rw [show step P a = _ from hn] at ha; cases ha
      | gets hw => obtain ⟨_, hw⟩ := hw; rw [hw] at ha; cases ha
    · rcases hd with ⟨s, hs⟩ | hf
      · cases hv with
        | here => exact no ha (.inl ⟨s, hs⟩)
        | next hn => exact shows_rests hs _ hn
      · exact no ha (.inr (forever_stays hf hv).2)
  -- where the second one waits and the first one has gone on with what came, the second one can go on with it, too
  have over {t d cs'} {x : M.Choice} {u e s} (hr : (plain P).To ((plain P).start g) t d) (ht : t.map Prod.snd = cs) (hd : (∃ s, (plain P).Shows d s) ∨ (plain P).Forever d)
      (hu : u.map Prod.snd ++ x :: cs' = cs) (h' : (plain Q).To ((plain Q).start g) u e) (hs : (plain Q).Shows e s) : ∃ e', (plain Q).gets e x e' := by
    rcases (h g).shows h' hs with ⟨t', a, m, s', hh, hr', ha, hm⟩ | hu'
    · have e : t'.map Prod.snd ++ x :: cs' = t.map Prod.snd := by rw [ht, ← hu, heard_choices hh]
      rcases plain_part hr hr' e with ⟨v, rfl, hv⟩ | ⟨hn, _⟩
      · rw [List.map_append, List.append_cancel_left_eq] at e
        cases hv with
        | here => cases e
        | next hn => exact absurd hn (shows_rests ha _)
        | gets _ hg => cases e; exact gets_alike hL ha hs hm hg
      · cases hn
    · exact absurd hu' (known hr ht hd hu)
  refine ⟨fun s hs => ?_, fun hf => ?_⟩
  · obtain ⟨t, d, ht, hr, hd⟩ := shows_to hs
    cases comes Q ((plain Q).start g) cs with
    | shows hu h' hs' =>
      rcases (h g).shows h' hs' with ⟨t', a, m, s', hh, hr', ha, hm⟩ | hu'
      · obtain ⟨_, rfl⟩ := plain_rests hr hr' (by rw [ht, ← hu, heard_choices hh]) (shows_rests hd) (shows_rests ha)
        cases shows_one hd ha
        exact ⟨m, _, hm, hu ▸ to_shows h' hs'⟩
      · exact absurd hu' (known hr ht (.inl ⟨s, hd⟩) (cs' := []) (by rw [List.append_nil, hu]))
    | forever hu h' hf =>
      rcases (h g).forever h' hf with ⟨t', a, hh, hr', ha⟩ | hu'
      · exfalso
        rcases plain_part hr hr' (by rw [ht, ← hu, heard_choices hh]) with ⟨v, _, hv⟩ | ⟨_, hv⟩
        · obtain ⟨_, hn⟩ := forever_moves (forever_stays ha hv).2; exact shows_rests hd _ hn
        · cases hv with
          | here => obtain ⟨_, hn⟩ := forever_moves ha; exact shows_rests hd _ hn
          | next hn => exact shows_rests hd _ hn
      · exact absurd hu' (known hr ht (.inl ⟨s, hd⟩) hu)
    | stops hu h' hs' => exact absurd ((h g).stops h' hs') (known hr ht (.inl ⟨s, hd⟩) hu)
    | over hu h' hs' hx => obtain ⟨e', he⟩ := over hr ht (.inl ⟨s, hd⟩) hu h' hs'; exact absurd he (hx e')
  · obtain ⟨t, d, ht, hr, hd⟩ := forever_to hf
    cases comes Q ((plain Q).start g) cs with
    | shows hu h' hs' =>
      exfalso
      rcases (h g).shows h' hs' with ⟨t', a, m, s', hh, hr', ha, hm⟩ | hu'
      · rcases plain_part (cs := []) hr hr' (by rw [ht, ← hu, heard_choices hh, List.append_nil]) with ⟨v, e, hv⟩ | ⟨_, hv⟩
        · cases hv with
          | here => obtain ⟨_, hn⟩ := forever_moves hd; exact shows_rests ha _ hn
          | next hn => exact shows_rests ha _ hn
          | gets =>
            have := congrArg List.length (heard_choices hh)
            have := congrArg List.length ht
            have := congrArg List.length hu
            simp only [e, List.length_map, List.length_append, List.length_cons] at *
            omega
        · obtain ⟨_, hn⟩ := forever_moves (forever_stays hd hv).2; exact shows_rests ha _ hn
      · exact absurd hu' (known hr ht (.inr hd) (cs' := []) (by rw [List.append_nil, hu]))
    | @forever u e cs' hu h' hf =>
      rcases (h g).forever h' hf with ⟨t', a, hh, hr', ha⟩ | hu'
      · have : cs' = [] := by
          rcases plain_part hr hr' (by rw [ht, ← hu, heard_choices hh]) with ⟨v, e, hv⟩ | ⟨hn, _⟩
          · obtain ⟨rfl, _⟩ := forever_stays ha hv
            have := congrArg List.length (heard_choices hh)
            have := congrArg List.length ht
            have := congrArg List.length hu
            simp only [e, List.length_map, List.length_append, List.append_nil] at *
            exact List.length_eq_zero_iff.1 (by omega)
          · exact hn
        subst this
        rw [← hu, List.append_nil]
        exact to_forever h' hf
      · exact absurd hu' (known hr ht (.inr hd) hu)
    | stops hu h' hs' => exact absurd ((h g).stops h' hs') (known hr ht (.inr hd) hu)
    | over hu h' hs' hx => obtain ⟨e', he⟩ := over hr ht (.inr hd) hu h' hs'; exact absurd he (hx e')

end

/-! ## Places that go together -/

section
variable {F G : Form M}

/-- From one place to another without an instruction, in at least one step. -/
inductive Form.Goes (F : Form M) (b : F.Body) : F.Place → F.Place → Prop where
  | one {p q} (h : F.turn b p = .goes q) : F.Goes b p q
  | more {p q r} (h : F.turn b p = .goes q) (hr : F.Goes b q r) : F.Goes b p r

/-- The same place, or one that the function comes to without an instruction. -/
def Form.Comes (F : Form M) (b : F.Body) (p q : F.Place) : Prop := p = q ∨ F.Goes b p q

/-- The function comes without an instruction to a place where nothing is known. -/
def Form.Stops (F : Form M) (b : F.Body) (p : F.Place) : Prop := ∃ q, F.Comes b p q ∧ F.turn b q = .stops

/-- Each function of the first program can do what that of the second one does. `At f p q` says of two places of `f` that they go together, and `Waits f p q` the same when each of
them waits for an instruction, which is the same one for both. -/
structure Follows (P : Program F) (Q : Program G) where
  At : M.Fn → F.Place → G.Place → Prop
  Waits : M.Fn → F.Place → G.Place → Prop
  enter : ∀ f args, At f (F.enter (P f) args) (G.enter (Q f) args)
  after : ∀ {f p q} e, Waits f p q → At f (F.after (P f) p e) (G.after (Q f) q e)
  /-- How long the second one can go on while the first one stays where it is. -/
  left : M.Fn → G.Place → Nat
  goes : ∀ {f p q q'}, At f p q → G.turn (Q f) q = .goes q' →
    (∃ p', F.Goes (P f) p p' ∧ At f p' q') ∨ (At f p q' ∧ left f q' < left f q) ∨ F.Stops (P f) p
  runs : ∀ {f p q op args}, At f p q → G.turn (Q f) q = .runs op args →
    (∃ p', F.Comes (P f) p p' ∧ F.turn (P f) p' = .runs op args ∧ Waits f p' q) ∨ F.Stops (P f) p
  ends : ∀ {f p q e}, At f p q → G.turn (Q f) q = .ends e → (∃ p', F.Comes (P f) p p' ∧ F.turn (P f) p' = .ends e) ∨ F.Stops (P f) p
  stops : ∀ {f p q}, At f p q → G.turn (Q f) q = .stops → F.Stops (P f) p

/-- Places that go together still do when objects are replaced in their variables. -/
structure Follows.Keeps {P : Program F} {Q : Program G} (h : Follows P Q) (mem : Memory M) : Prop where
  at_ : ∀ {f p q} (s : mem.Ref → mem.Ref), h.At f p q → h.At f (F.map (mem.onValue s) p) (G.map (mem.onValue s) q)
  waits : ∀ {f p q} (s : mem.Ref → mem.Ref), h.Waits f p q → h.Waits f (F.map (mem.onValue s) p) (G.map (mem.onValue s) q)
  left : ∀ {f q} (s : mem.Ref → mem.Ref), h.left f (G.map (mem.onValue s) q) = h.left f q

namespace Follows

variable {P : Program F} {Q : Program G} (h : Follows P Q)

inductive LayerAt : Layer F → Layer G → Prop where
  | function {f p q} (hw : h.Waits f p q) : LayerAt (.function f p) (.function f q)
  | instr {g} : LayerAt (.instr g) (.instr g)

/-- The same is running, in the same world. -/
inductive ConfAt : Conf F → Conf G → Prop where
  | function {f p q w b b'} (hp : h.At f p q) (hb : Pairs h.LayerAt b b') : ConfAt ⟨.function f p w, b⟩ ⟨.function f q w, b'⟩
  | instr {g b b'} (hb : Pairs h.LayerAt b b') : ConfAt ⟨.instr g, b⟩ ⟨.instr g, b'⟩

variable {h}

/-- What is below goes on alike. -/
theorem goesBack_at {b : List (Layer F)} {b' : List (Layer G)} (hb : Pairs h.LayerAt b b') (e : End M.Value) (w : M.World) :
    (goesBack P e w b = .ended e w ∧ goesBack Q e w b' = .ended e w) ∨ ∃ c d, goesBack P e w b = .next c ∧ goesBack Q e w b' = .next d ∧ h.ConfAt c d := by
  cases hb with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons ha hb => cases ha with
    | function hw => exact .inr ⟨_, _, rfl, rfl, .function (h.after e hw) hb⟩
    | instr => exact .inr ⟨_, _, rfl, rfl, .instr hb⟩

/-- What a step of the second program comes to, in the terms of a step of the first one. `goes` says that a function goes from one place to another. -/
inductive Steps (P : Program F) (Q : Program G) (left : M.Fn → G.Place → Nat) (c : Conf F) (d : Conf G) (At : Conf F → Conf G → Prop) : Stage G → Prop where
  /-- The function of the first one goes some steps without an instruction. -/
  | goes {f p p' q q' w b b'} (hc : c = ⟨.function f p w, b⟩) (hd : d = ⟨.function f q w, b'⟩) (ht : G.turn (Q f) q = .goes q') (hg : F.Goes (P f) p p')
      (ha : At ⟨.function f p' w, b⟩ ⟨.function f q' w, b'⟩) : Steps P Q left c d At (.next ⟨.function f q' w, b'⟩)
  /-- It goes some steps, or none, and then it makes one that leads to the same. -/
  | step {c₁ c' d'} (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') (hs : ReactCompiler.step P c₁ = .next c')
      (ho : ∀ (mem : Memory M) (o : Past mem), o.after P c₁ = o.after Q d) (hd : At c' d') : Steps P Q left c d At (.next d')
  | stays {f q q' w b} (hd : d = ⟨.function f q w, b⟩) (ht : G.turn (Q f) q = .goes q') (hl : left f q' < left f q) (hc : At c ⟨.function f q' w, b⟩) :
      Steps P Q left c d At (.next ⟨.function f q' w, b⟩)
  | needs {g k l} (hs : ReactCompiler.step P c = .needs g k) (hk : ∀ x, (k x = none ∧ l x = none) ∨ ∃ c' d', k x = some c' ∧ l x = some d' ∧ At c' d') : Steps P Q left c d At (.needs g l)
  | ended {c₁ e w} (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') (hs : ReactCompiler.step P c₁ = .ended e w) :
      Steps P Q left c d At (.ended e w)
  | stops {c₁ s} (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') (hs : ReactCompiler.step P c₁ = .stopped) :
      Steps P Q left c d At s

theorem comes_now {f : M.Fn} {p p' : F.Place} {w : M.World} {b : List (Layer F)} (h : F.Comes (P f) p p') : (⟨.function f p' w, b⟩ : Conf F) = ⟨.function f p w, b⟩ ∨
    ∃ g q q' v a, (⟨.function f p w, b⟩ : Conf F) = ⟨.function g q v, a⟩ ∧ (⟨.function f p' w, b⟩ : Conf F) = ⟨.function g q' v, a⟩ ∧ F.Goes (P g) q q' := by
  rcases h with rfl | h
  · exact .inl rfl
  · exact .inr ⟨f, p, p', w, b, rfl, rfl, h⟩

/-- Each step of the second program is followed by the first one. -/
theorem step_at {c : Conf F} {d : Conf G} (hc : h.ConfAt c d) : Steps P Q h.left c d h.ConfAt (ReactCompiler.step Q d) := by
  cases hc with
  | @function f p q w b b' hp hb =>
    have stops {s} (hs : F.Stops (P f) p) : Steps P Q h.left ⟨.function f p w, b⟩ ⟨.function f q w, b'⟩ h.ConfAt s := by
      obtain ⟨p', hc, ht⟩ := hs
      exact .stops (comes_now hc) (by simp only [ReactCompiler.step, ht])
    cases ht : G.turn (Q f) q with
    | goes q' =>
      simp only [ReactCompiler.step, ht]
      rcases h.goes hp ht with ⟨p', hg, hp'⟩ | ⟨hp', hl⟩ | hs
      · exact .goes rfl rfl ht hg (.function hp' hb)
      · exact .stays rfl ht hl (.function hp' hb)
      · exact stops hs
    | runs op args =>
      simp only [ReactCompiler.step, ht]
      rcases h.runs hp ht with ⟨p', hc, ht', hw⟩ | hs
      · exact .step (comes_now hc) (by simp only [ReactCompiler.step, ht']) (fun _ _ => by simp only [Past.after, ht, ht']) (.instr (.cons (.function hw) hb))
      · exact stops hs
    | ends e =>
      simp only [ReactCompiler.step, ht]
      rcases h.ends hp ht with ⟨p', hc, ht'⟩ | hs
      · rcases goesBack_at (P := P) (Q := Q) hb e w with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, hd⟩
        · rw [h₂]; exact .ended (comes_now hc) (by simp only [ReactCompiler.step, ht', h₁])
        · rw [h₂]; exact .step (comes_now hc) (by simp only [ReactCompiler.step, ht', h₁]) (fun _ o => by simp only [Past.after, ht, ht']; cases o.calls <;> rfl) hd
      · exact stops hs
    | stops => exact stops (h.stops hp ht)
  | @instr g b b' hb =>
    cases hg : M.step g with
    | next g' => simp only [ReactCompiler.step, hg]; exact .step (.inl rfl) (by simp only [ReactCompiler.step, hg]) (fun _ _ => rfl) (.instr hb)
    | needs k =>
      simp only [ReactCompiler.step, hg]
      refine .needs (by simp only [ReactCompiler.step, hg]; rfl) fun x => ?_
      cases k x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some g' => exact .inr ⟨_, _, rfl, rfl, .instr hb⟩
    | calls f args w =>
      simp only [ReactCompiler.step, hg]
      exact .step (.inl rfl) (by simp only [ReactCompiler.step, hg]) (fun _ _ => rfl) (.function (h.enter f args) (.cons .instr hb))
    | ends e w =>
      simp only [ReactCompiler.step, hg]
      rcases goesBack_at (P := P) (Q := Q) hb e w with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, hd⟩
      · rw [h₂]; exact .ended (.inl rfl) (by simp only [ReactCompiler.step, hg, h₁])
      · rw [h₂]; exact .step (.inl rfl) (by simp only [ReactCompiler.step, hg, h₁]) (fun _ _ => rfl) hd
    | stops => exact .stops (.inl rfl) (by simp only [ReactCompiler.step, hg])

/-! ### As they are written -/

theorem plain_goes {f : M.Fn} {p p' : F.Place} (hg : F.Goes (P f) p p') (w : M.World) (b : List (Layer F)) : (plain P).Plus ⟨.function f p w, b⟩ ⟨.function f p' w, b⟩ := by
  induction hg with
  | one ht => exact ⟨_, show ReactCompiler.step P _ = _ by simp only [ReactCompiler.step, ht], .here⟩
  | more ht _ ih => exact ⟨_, show ReactCompiler.step P _ = _ by simp only [ReactCompiler.step, ht], ih.star⟩

theorem plain_comes {c c₁ : Conf F} (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') : (plain P).Star c c₁ := by
  rcases hc with rfl | ⟨f, p, p', w, b, rfl, rfl, hg⟩
  · exact .here
  · exact (plain_goes hg w b).star

/-- How long the function that is running can go on while that of the first program stays where it is. -/
def confLeft (left : M.Fn → G.Place → Nat) (d : Conf G) : Nat := match d.now with
  | .function f q _ => left f q
  | .instr _ => 0

/-- spec 002 FR1: what the second program does, the first one does. -/
theorem covers_plain (h : Follows P Q) (g : M.Going) : Covers (.equal M) g (plain P) (plain Q) := by
  have start : h.ConfAt ((plain P).start g) ((plain Q).start g) := .instr .nil
  refine .of_states (A := plain P) (B := plain Q) h.ConfAt (confLeft h.left) start (fun {a b b'} hab hn => ?_) (fun {a b s} hab hs => ?_) (fun {a b g' x b'} hab hw hg => ?_)
    (fun {a b} hab hs => ?_)
  · have hs := step_at hab
    rw [show ReactCompiler.step Q b = .next b' from hn] at hs
    cases hs with
    | goes hc _ _ hg ha => subst hc; exact .inl ⟨_, plain_goes hg _ _, ha⟩
    | step hc hs _ hd => exact .inl ⟨_, (plain_comes hc).plus ⟨_, hs, .here⟩, hd⟩
    | stays hd _ hl hc => subst hd; exact .inr (.inl ⟨hc, hl⟩)
    | stops hc hs => exact .inr (.inr ⟨_, plain_comes hc, hs⟩)
  · have hst := step_at hab
    cases hs with
    | waits hw =>
      obtain ⟨k, hw⟩ := hw
      rw [hw] at hst
      cases hst with
      | needs hs hk => exact .inl ⟨a, (), _, .here, .waits ⟨_, hs⟩, .waits rfl⟩
      | stops hc hs => exact .inr ⟨_, plain_comes hc, hs⟩
    | ended he =>
      rw [show ReactCompiler.step Q b = _ from he] at hst
      cases hst with
      | ended hc hs => exact .inl ⟨_, (), _, plain_comes hc, .ended hs, .ended (.refl (fun _ => rfl) _) rfl⟩
      | stops hc hs => exact .inr ⟨_, plain_comes hc, hs⟩
  · have hst := step_at hab
    obtain ⟨g'', l, hl, hx⟩ := hg
    obtain ⟨_, hw⟩ := hw
    obtain rfl : g'' = g' := by rw [hl] at hw; cases hw; rfl
    rw [hl] at hst
    cases hst with
    | @needs _ k _ hs hk =>
      rcases hk x with ⟨_, hn⟩ | ⟨c', d', hc', hd', hab'⟩
      · rw [hn] at hx; cases hx
      · rw [hd'] at hx; cases hx
        exact .inl ⟨a, g'', (), c', .here, ⟨k, hs⟩, rfl, ⟨g'', k, hs, hc'⟩, hab'⟩
    | stops hc hs => exact .inr ⟨_, plain_comes hc, hs⟩
  · have hst := step_at hab
    rw [show ReactCompiler.step Q b = _ from hs] at hst
    cases hst with
    | stops hc hs => exact ⟨_, plain_comes hc, hs⟩

/-- spec 002 FR1: the two programs are the same. -/
theorem same (h : Follows P Q) : Same (.equal M) P Q := .of_covers (Likeness.equal_lawful M) h.covers_plain

/-! ### When objects are reused -/

theorem reusing_goes {mem : Memory M} {f : M.Fn} {p p' : F.Place} (hg : F.Goes (P f) p p') (w : M.World) (b : List (Layer F)) (o : Past mem) :
    (reusing mem P).Plus (⟨.function f p w, b⟩, o) (⟨.function f p' w, b⟩, o) := by
  have first {p q : F.Place} (ht : F.turn (P f) p = .goes q) : (reusing mem P).next (⟨.function f p w, b⟩, o) (⟨.function f q w, b⟩, o) :=
    ⟨_, .nothing, by simp only [ReactCompiler.step, ht], fun _ _ => rfl, by simp only [Past.after, ht]⟩
  induction hg with
  | one ht => exact ⟨_, first ht, .here⟩
  | more ht _ ih => exact ⟨_, first ht, ih.star⟩

theorem reusing_comes {mem : Memory M} {c c₁ : Conf F} (o : Past mem) (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') :
    (reusing mem P).Star (c, o) (c₁, o) := by
  rcases hc with rfl | ⟨f, p, p', w, b, rfl, rfl, hg⟩
  · exact .here
  · exact (reusing_goes hg w b o).star

theorem _root_.ReactCompiler.Past.Reuses.trans {mem : Memory M} {a b c : Conf F × Past mem} (h : Past.Reuses a b) (h' : Past.Reuses b c) : Past.Reuses a c := by
  induction h with
  | nothing => exact h'
  | objects hc hr _ ih => exact .objects hc hr (ih h')

/-- Before the first step objects can be replaced. -/
theorem _root_.ReactCompiler.Past.Reuses.plus {mem : Memory M} {a b c : Conf F × Past mem} (h : Past.Reuses a b) (h' : (reusing mem P).Plus b c) : (reusing mem P).Plus a c := by
  obtain ⟨t, ⟨d, hd, hs⟩, hr⟩ := h'
  exact ⟨t, ⟨d, h.trans hd, hs⟩, hr⟩

theorem layers_at {mem : Memory M} (hk : h.Keeps mem) (s : mem.Ref → mem.Ref) {b : List (Layer F)} {b' : List (Layer G)} (hb : Pairs h.LayerAt b b') :
    Pairs h.LayerAt (b.map (·.on mem s)) (b'.map (·.on mem s)) := by
  induction hb with
  | nil => exact .nil
  | cons hl _ ih =>
    refine .cons ?_ ih
    cases hl with
    | function hw => exact .function (hk.waits s hw)
    | instr => exact .instr

/-- What is replaced in the second program is replaced in the first one. -/
theorem reuses_at {mem : Memory M} (hk : h.Keeps mem) {b d : Conf G × Past mem} (hr : Past.Reuses b d) :
    ∀ {a : Conf F × Past mem}, a.2 = b.2 → h.ConfAt a.1 b.1 → ∃ a', Past.Reuses a a' ∧ a'.2 = d.2 ∧ h.ConfAt a'.1 d.1 := by
  induction hr with
  | nothing => exact fun {a} ho hc => ⟨a, .nothing, ho, hc⟩
  | @objects f q w w' below o c calls s d hcalls hrep _ ih =>
    intro a ho hc
    obtain ⟨a, o'⟩ := a
    simp only at ho hc
    subst ho
    cases hc with
    | @function _ p _ _ b _ hp hb =>
      obtain ⟨a', hr', ho', hc'⟩ := ih (a := (⟨.function f (F.map (mem.onValue s) p) w', b.map (·.on mem s)⟩, o'.with s c calls)) rfl (.function (hk.at_ s hp) (layers_at hk s hb))
      exact ⟨a', .objects hcalls hrep hr', ho', hc'⟩

theorem ConfAt.world {mem : Memory M} {c : Conf F} {d : Conf G} (hc : h.ConfAt c d) : c.world mem = d.world mem := by cases hc <;> rfl

theorem comes_world {mem : Memory M} {c c₁ : Conf F} (hc : c₁ = c ∨ ∃ f p p' w b, c = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') :
    c₁.world mem = c.world mem := by
  rcases hc with rfl | ⟨f, p, p', w, b, rfl, rfl, _⟩ <;> rfl

theorem after_goes {mem : Memory M} {f : M.Fn} {q q' : G.Place} {w : M.World} {b : List (Layer G)} (ht : G.turn (Q f) q = .goes q') (o : Past mem) :
    o.after Q ⟨.function f q w, b⟩ = o := by simp only [Past.after, ht]

theorem left_reuses {mem : Memory M} (hk : h.Keeps mem) {b d : Conf G × Past mem} (hr : Past.Reuses b d) : confLeft h.left d.1 = confLeft h.left b.1 := by
  induction hr with
  | nothing => rfl
  | objects _ _ _ ih => exact ih.trans (hk.left _)

/-- spec 002 FR1, spec 001 FR2: what the second program does when objects are reused, the first one does when objects are reused. -/
theorem covers (h : Follows P Q) {mem : Memory M} (hk : h.Keeps mem) (g : M.Going) : Covers (.equal M) g (reusing mem P) (reusing mem Q) := by
  -- the first run is where the second one is when it has replaced what that one has
  let At (a : Conf F × Past mem) (b : Conf G × Past mem) : Prop := ∃ a₁, Past.Reuses a a₁ ∧ a₁.2 = b.2 ∧ h.ConfAt a₁.1 b.1
  have start : At ((reusing mem P).start g) ((reusing mem Q).start g) := ⟨_, .nothing, rfl, .instr .nil⟩
  have before {a : Conf F × Past mem} {b d : Conf G × Past mem} (hab : At a b) (hr : Past.Reuses b d) : At a d := by
    obtain ⟨a₁, hr₁, ho, hc⟩ := hab
    obtain ⟨a₂, hr₂, ho, hc⟩ := reuses_at hk hr ho hc
    exact ⟨a₂, hr₁.trans hr₂, ho, hc⟩
  have stop {a a₁ : Conf F × Past mem} {c₁ : Conf F} (hr : Past.Reuses a a₁)
      (hc : c₁ = a₁.1 ∨ ∃ f p p' w b, a₁.1 = ⟨.function f p w, b⟩ ∧ c₁ = ⟨.function f p' w, b⟩ ∧ F.Goes (P f) p p') (hs : ReactCompiler.step P c₁ = .stopped) :
      (reusing mem P).MayStop a := by
    obtain ⟨a₁, o⟩ := a₁
    rcases hc with rfl | ⟨f, p, p', w, b, rfl, rfl, hg⟩
    · exact ⟨a, .here, _, hr, hs⟩
    · exact ⟨_, (hr.plus (reusing_goes hg w b o)).star, _, .nothing, hs⟩
  have waits {a : Conf F × Past mem} {b : Conf G × Past mem} {g k} (hab : At a b) (hw : ReactCompiler.step Q b.1 = .needs g k) : a.2 = b.2 ∧ h.ConfAt a.1 b.1 := by
    obtain ⟨a₁, hr, ho, hc⟩ := hab
    cases hr with
    | nothing => exact ⟨ho, hc⟩
    | objects hcalls hrep hr =>
      -- only an instruction waits
      exfalso
      have function {c d : Conf F × Past mem} (hr : Past.Reuses c d) : (∃ f p w b, c.1 = ⟨.function f p w, b⟩) → ∃ f p w b, d.1 = ⟨.function f p w, b⟩ := by
        induction hr with
        | nothing => exact id
        | objects _ _ _ ih => exact fun _ => ih ⟨_, _, _, _, rfl⟩
      obtain ⟨f, p, w, b', e⟩ := function hr ⟨_, _, _, _, rfl⟩
      obtain ⟨⟨now, below⟩, o⟩ := b
      rw [e] at hc
      cases hc
      simp only [ReactCompiler.step] at hw
      split at hw <;> first
        | cases hw
        | (unfold goesBack at hw; split at hw <;> cases hw)
  refine .of_states (A := reusing mem P) (B := reusing mem Q) At (fun b => confLeft h.left b.1) start (fun {a b b'} hab hn => ?_) (fun {a b s} hab hs => ?_)
    (fun {a b g' x b'} hab hw hg => ?_) (fun {a b} hab hs => ?_)
  · obtain ⟨d, hr, hs, hl, ho'⟩ := hn
    have hm := left_reuses hk hr
    obtain ⟨a₁, hr₁, ho, hc⟩ := before hab hr
    obtain ⟨b', o'⟩ := b'
    obtain ⟨d, o⟩ := d
    obtain ⟨c, o₁⟩ := a₁
    simp only at hs hl ho' hm ho hc
    subst ho'; subst ho
    have hst := step_at hc
    rw [hs] at hst
    cases hst with
    | @goes f p p' q q' w l l' hc hd ht hg ha =>
      subst hc; subst hd
      exact .inl ⟨(⟨.function f p' w, l⟩, o₁), hr₁.plus (reusing_goes hg w l o₁), (⟨.function f p' w, l⟩, o₁), .nothing, (after_goes (w := w) (b := l') ht o₁).symm, ha⟩
    | @step c₁ c' d' hc₁ hs₁ ho hd =>
      refine .inl ⟨(c', o₁.after P c₁), hr₁.plus ((reusing_comes o₁ hc₁).plus ⟨(c', o₁.after P c₁), ⟨(c₁, o₁), .nothing, hs₁, fun r hr => ?_, rfl⟩, .here⟩),
        (c', o₁.after P c₁), .nothing, ho mem o₁, hd⟩
      have := hl r hr
      rw [← hd.world, ← hc.world, ← comes_world hc₁] at this
      exact this
    | @stays f q q' w l' hd ht hl' hc' =>
      subst hd
      exact .inr (.inl ⟨⟨_, hr₁, (after_goes (w := w) (b := l') ht o₁).symm, hc'⟩, hm ▸ hl'⟩)
    | stops hc hs => exact .inr (.inr (stop hr₁ hc hs))
  · cases hs with
    | waits hw =>
      obtain ⟨k, hw⟩ := hw
      obtain ⟨ho, hc⟩ := waits hab hw
      have hst := step_at hc
      rw [hw] at hst
      cases hst with
      | needs hs hk => exact .inl ⟨a, (), _, .here, .waits ⟨_, hs⟩, .waits rfl⟩
      | stops hc hs => exact .inr (stop .nothing hc hs)
    | ended he =>
      obtain ⟨d, hr, he⟩ := he
      obtain ⟨⟨c, o₁⟩, hr₁, ho, hc⟩ := before hab hr
      have hst := step_at hc
      rw [he] at hst
      cases hst with
      | @ended c₁ e w hc hs =>
        rcases hc with rfl | ⟨f, p, p', w', b, rfl, rfl, hg⟩
        · exact .inl ⟨a, (), _, .here, .ended ⟨_, hr₁, hs⟩, .ended (.refl (fun _ => rfl) _) rfl⟩
        · exact .inl ⟨_, (), _, (hr₁.plus (reusing_goes hg w' b o₁)).star, .ended ⟨_, .nothing, hs⟩, .ended (.refl (fun _ => rfl) _) rfl⟩
      | stops hc hs => exact .inr (stop hr₁ hc hs)
  · obtain ⟨g'', l, hl, hx, hkept, ho'⟩ := hg
    obtain ⟨_, hw⟩ := hw
    obtain rfl : g'' = g' := by rw [hl] at hw; cases hw; rfl
    obtain ⟨ho, hc⟩ := waits hab hl
    have hst := step_at hc
    rw [hl] at hst
    cases hst with
    | @needs _ k _ hs hk =>
      rcases hk x with ⟨_, hn⟩ | ⟨c', d', hc', hd', hab'⟩
      · rw [hn] at hx; cases hx
      · rw [hd'] at hx; cases hx
        refine .inl ⟨a, g'', (), (c', a.2), .here, ⟨k, hs⟩, rfl, ⟨g'', k, hs, hc', fun r hr => ?_, rfl⟩, _, .nothing, ho.trans ho'.symm, hab'⟩
        have := hkept r (ho ▸ hr)
        rw [← hab'.world, ← hc.world] at this
        exact this
    | stops hc hs => exact .inr (stop .nothing hc hs)
  · obtain ⟨d, hr, hs⟩ := hs
    obtain ⟨a₁, hr₁, ho, hc⟩ := before hab hr
    have hst := step_at hc
    rw [hs] at hst
    cases hst with
    | stops hc hs => exact stop hr₁ hc hs

end Follows

end

end ReactCompiler
