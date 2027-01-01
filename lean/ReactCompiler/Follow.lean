import ReactCompiler.Safe

/-!
# How one program follows another

To show that the first of two programs can do whatever the second one does, one says which states of theirs go together, and shows that every step of the second one leads to states
that go together again, when the first one does some steps (`Covers.of_ranks`). When each can do what the other one does, they are the same (`Same.of_covers`).

For one function at a time that is `ReactCompiler.Simulates`.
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

/-- `At r a b`: these states go together. Each step of the second run is followed by some of the first one, or it doesn't move. That can't go on for ever, since then `r` is less. -/
theorem Covers.of_ranks {L : Likeness M} {g : M.Going} {A B : Runs M} {α : Type} {less : α → α → Prop} (wf : WellFounded less) (At : α → A.State → B.State → Prop)
    (start : ∃ r, At r (A.start g) (B.start g))
    (next : ∀ {r a b b'}, At r a b → B.next b b' → (∃ a' r', A.Plus a a' ∧ At r' a' b') ∨ (∃ r', less r' r ∧ At r' a b') ∨ A.MayStop a)
    (shows : ∀ {r a b s}, At r a b → B.Shows b s → (∃ a' m s', A.Star a a' ∧ A.Shows a' s' ∧ L.Sees m s' s) ∨ A.MayStop a)
    (gets : ∀ {r a b h x b'}, At r a b → B.waits b h → B.gets b x b' →
      (∃ a₁ g' m a' r', A.Star a a₁ ∧ A.waits a₁ g' ∧ L.asks m g' h ∧ A.gets a₁ x a' ∧ At r' a' b') ∨ A.MayStop a)
    (stops : ∀ {r a b}, At r a b → B.stops b → A.MayStop a) : Covers L g A B := by
  have unknown {t t' a} (ht : Heard L t' t) (ha : A.To (A.start g) t' a) (hs : A.MayStop a) : A.Unknown L g t := by
    obtain ⟨u, hu, hs⟩ := hs
    exact ⟨t, [], t', u, (List.append_nil t).symm, ht, by simpa using ha.trans hu.to, hs⟩
  -- along a run of the second one
  have along : ∀ {b t b'}, B.To b t b' → ∀ {r t₀ t₀' a}, Heard L t₀' t₀ → A.To (A.start g) t₀' a → At r a b →
      (∃ r' t' a', Heard L t' (t₀ ++ t) ∧ A.To (A.start g) t' a' ∧ At r' a' b') ∨ A.Unknown L g (t₀ ++ t) := by
    intro b t b' h
    induction h with
    | here => intro r t₀ t₀' a ht ha hab; exact .inl ⟨r, t₀', a, by simpa using ht, ha, hab⟩
    | @next s s' t u h _ ih =>
      intro r t₀ t₀' a ht ha hab
      rcases next hab h with ⟨a', _, hp, hab'⟩ | ⟨_, _, hab'⟩ | hs
      · exact ih ht (by simpa using ha.trans hp.star.to) hab'
      · exact ih ht ha hab'
      · exact .inr ((unknown ht ha hs).more t)
    | @gets s h x s' t u hw hg _ ih =>
      intro r t₀ t₀' a ht ha hab
      rcases gets hab hw hg with ⟨a₁, g', m, a', _, hr, hw', hm, hg', hab'⟩ | hs
      · have := ih (t₀ := t₀ ++ [(h, x)]) (t₀' := t₀' ++ [(g', x)]) (Pairs.append ht (.cons ⟨⟨m, hm⟩, rfl⟩ .nil)) (ha.trans (by simpa using hr.to.trans (.gets hw' hg' .here))) hab'
        simpa using this
      · exact .inr ((unknown ht ha hs).more _)
  have along {t b} (h : B.To (B.start g) t b) : (∃ r t' a, Heard L t' t ∧ A.To (A.start g) t' a ∧ At r a b) ∨ A.Unknown L g t := along h .nil .here start.choose_spec
  refine ⟨fun h hs => ?_, fun h hf => ?_, fun h hs => ?_⟩
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · rcases shows hab hs with ⟨a', m, s', hr, hs', hm⟩ | hs
      · exact .inl ⟨t', a', m, s', ht, by simpa using ha.trans hr.to, hs', hm⟩
      · exact .inr (unknown ht ha hs)
    · exact .inr hu
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · obtain ⟨f, rfl, hf⟩ := hf
      by_cases hs : ∃ a', A.Star a a' ∧ A.MayStop a'
      · obtain ⟨a', hr, hs⟩ := hs
        exact .inr (unknown ht ha (hr.mayStop hs))
      · refine .inl ⟨t', a, ht, ha, .of_states (S := fun x => A.Star a x ∧ ∃ n r, At r x (f n)) ?_ ⟨.here, 0, r, hab⟩⟩
        rintro x ⟨hr, n, r, hx⟩
        have : ∀ r n, At r x (f n) → ∃ y, A.Plus x y ∧ A.Star a y ∧ ∃ n r, At r y (f n) := by
          intro r
          induction r using wf.induction with
          | _ r ih =>
            intro n hx
            rcases next hx (hf n) with ⟨y, _, hp, hy⟩ | ⟨r', hl, hy⟩ | hs'
            · exact ⟨y, hp, hr.trans hp.star, n + 1, _, hy⟩
            · exact ih r' hl (n + 1) hy
            · exact absurd ⟨x, hr, hs'⟩ hs
        exact this r n hx
    · exact .inr hu
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · exact unknown ht ha (stops hab hs)
    · exact hu

/-- The same when `left` says of the states of the second run how long it can go on while the first one doesn't move. -/
theorem Covers.of_states {L : Likeness M} {g : M.Going} {A B : Runs M} (At : A.State → B.State → Prop) (left : B.State → Nat) (start : At (A.start g) (B.start g))
    (next : ∀ {a b b'}, At a b → B.next b b' → (∃ a', A.Plus a a' ∧ At a' b') ∨ (At a b' ∧ left b' < left b) ∨ A.MayStop a)
    (shows : ∀ {a b s}, At a b → B.Shows b s → (∃ a' m s', A.Star a a' ∧ A.Shows a' s' ∧ L.Sees m s' s) ∨ A.MayStop a)
    (gets : ∀ {a b h x b'}, At a b → B.waits b h → B.gets b x b' → (∃ a₁ g' m a', A.Star a a₁ ∧ A.waits a₁ g' ∧ L.asks m g' h ∧ A.gets a₁ x a' ∧ At a' b') ∨ A.MayStop a)
    (stops : ∀ {a b}, At a b → B.stops b → A.MayStop a) : Covers L g A B := by
  refine .of_ranks Nat.lt_wfRel.wf (fun r a b => At a b ∧ left b = r) ⟨_, start, rfl⟩ ?_ (fun h => shows h.1) ?_ fun h => stops h.1
  · rintro r a b b' ⟨h, rfl⟩ hn
    rcases next h hn with ⟨a', hp, h⟩ | ⟨h, hl⟩ | hs
    · exact .inl ⟨a', _, hp, h, rfl⟩
    · exact .inr (.inl ⟨_, hl, h, rfl⟩)
    · exact .inr (.inr hs)
  · rintro r a b g x b' ⟨h, rfl⟩ hw hg
    rcases gets h hw hg with ⟨a₁, g', m, a', hr, hw, hm, hg, h⟩ | hs
    · exact .inl ⟨a₁, g', m, a', _, hr, hw, hm, hg, h, rfl⟩
    · exact .inr hs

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
      cases hx' : k' x with
      | some e' => exact ⟨e', g', k', hk', hx'⟩
      | none => rw [(hn x).2 ((hL.asks_same hg hl hl' x).2 ((hn' x).1 hx'))] at hx; cases hx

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

/-! ## When objects are replaced -/

section
variable {F : Form M} {P : Program F} {mem : Memory M}

theorem Past.Reuses.trans {a b c : Conf F × Past mem} (h : Past.Reuses a b) (h' : Past.Reuses b c) : Past.Reuses a c := by
  induction h with
  | nothing => exact h'
  | objects hc hr _ ih => exact .objects hc hr (ih h')

/-- Before the first step objects can be replaced. -/
theorem Past.Reuses.plus {a b c : Conf F × Past mem} (h : Past.Reuses a b) (h' : (reusing mem P).Plus b c) : (reusing mem P).Plus a c := by
  obtain ⟨t, ⟨d, hd, hs⟩, hr⟩ := h'
  exact ⟨t, ⟨d, h.trans hd, hs⟩, hr⟩

end

end ReactCompiler
