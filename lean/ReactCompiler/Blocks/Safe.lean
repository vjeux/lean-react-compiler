import ReactCompiler.Blocks.Skip

/-!
# Functions that remember are safe

`safe` puts the steps together: when the blocks of a program are fine (`Fine`), what it does when it remembers them is what it can do when objects may be reused.
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {near : M.World → M.World → Prop} {g₀ : M.Going}

/-- What comes after something came from outside. -/
theorem needs_now {c : Conf (Tree.form M)} {g : M.Going} {k : M.Choice → Option (Conf (Tree.form M))} (h : step P c = .needs g k) :
    c.now = .instr g ∧ ∃ l, M.step g = .needs l ∧ k = fun x => (l x).map fun g' => ⟨.instr g', c.below⟩ := by
  obtain ⟨now, b⟩ := c
  cases now with
  | function f p w =>
    cases hp : turn p with
    | goes => rw [step_goes hp] at h; cases h
    | runs => rw [step_runs hp] at h; cases h
    | ends => rw [step_ends hp] at h; unfold goesBack at h; split at h <;> cases h
    | stops => rw [step_stops hp] at h; cases h
  | instr g' =>
    simp only [step] at h
    cases hg : M.step g' with
    | next => rw [hg] at h; cases h
    | calls => rw [hg] at h; cases h
    | ends => rw [hg] at h; simp only at h; unfold goesBack at h; split at h <;> cases h
    | stops => rw [hg] at h; cases h
    | needs l => rw [hg] at h; cases h; exact ⟨rfl, l, hg, rfl⟩

section
variable (hL : L.Lawful) (hF : F.Lawful) (hS : L.Sweeps mem) (hP : Setup L mem P near) (hfine : Fine P F near g₀)
include hL hF hS hP hfine

/-- spec 002 FR2, spec 001 FR2: a program whose blocks are fine is safe when it remembers them: whatever it does then, it can do as it is written when objects may be reused. React
can give any cache that an earlier call for the same instance has left, and can throw them away at any time. -/
theorem safe (hwhole : F.whole g₀) : Safe mem L g₀ P (remembering near Eq P) := by
  refine ⟨?_, remembering_moves near Eq P⟩
  have stop {c : Conf (Tree.form M)} {o : Past mem} (h : step P c = .stopped) : (reusing mem P).MayStop (c, o) := ⟨(c, o), .here, (c, o), .nothing, h⟩
  refine .of_states (A := reusing mem P) (B := remembering near Eq P) (fun a b => ∃ ℓ m, Beside L F P near g₀ (a, ℓ) m b) (fun _ => 0) ?_ (fun {a b b'} hab hn => ?_)
    (fun {a b s} hab hs => ?_) (fun {a b h y b'} hab hw hg => ?_) (fun {a b} hab hs => ?_)
  · obtain ⟨m, hm⟩ := hL.self g₀
    exact ⟨[], m, ⟨.here, fun _ h => (by cases h), .nil, .instr hm hwhole .nil, .nil, fun _ _ _ h => h.elim, fun _ h => h.elim⟩, .inl fun _ h => by cases h⟩
  · obtain ⟨ℓ, m, hab⟩ := hab
    obtain ⟨a, o⟩ := a
    obtain ⟨d, k⟩ := b
    obtain ⟨d', k'⟩ := b'
    rcases hn with ⟨κ, hgives, hstep, rfl⟩ | hskip
    · rcases beside_step hL hF hP hfine hab hgives hstep with ⟨x', n, hnext, hab'⟩ | hs
      · exact .inl ⟨x'.1, ⟨_, hnext, .here⟩, x'.2, n, hab'⟩
      · exact .inr (.inr (stop hs))
    · obtain ⟨x', n, hplus, hab'⟩ := beside_skip hL hF hS hP hfine hab hskip
      exact .inl ⟨x'.1, hplus, x'.2, n, hab'⟩
  · obtain ⟨ℓ, m, hab⟩ := hab
    obtain ⟨a, o⟩ := a
    have hst := step_both hL hF (P := P) hab.common.conf
    cases hs with
    | waits hw =>
      obtain ⟨k, hw⟩ := hw
      rw [hw] at hst
      cases hst with
      | needs hs hg => exact .inl ⟨(a, o), m, _, .here, .waits ⟨_, hs⟩, .waits (hL.going_asks hg)⟩
      | stops hs => exact .inr (stop hs)
    | ended he =>
      rw [show step P b.1 = _ from he] at hst
      cases hst with
      | ended hs he hw => exact .inl ⟨(a, o), _, _, .here, .ended ⟨(a, o), .nothing, hs⟩, .ended he (hL.world_leaves hw)⟩
      | stops hs => exact .inr (stop hs)
  · obtain ⟨ℓ, m, hab⟩ := hab
    obtain ⟨a, o⟩ := a
    obtain ⟨d, κ⟩ := b
    obtain ⟨d', κ'⟩ := b'
    have hst := step_both hL hF (P := P) hab.common.conf
    obtain ⟨g', l, hl, hx, rfl⟩ := hg
    obtain ⟨_, hw⟩ := hw
    obtain rfl : g' = h := by rw [hl] at hw; cases hw; rfl
    rw [hl] at hst
    cases hst with
    | stops hs => exact .inr (stop hs)
    | @needs g _ k _ hs hg hk =>
      rcases hk y with ⟨_, hn⟩ | ⟨a', d'', n, ha', hd', hn, hc'⟩
      · rw [hn] at hx; cases hx
      · rw [hd'] at hx; cases hx
        have hmove : Later P ((a, o), ℓ) ((a', o), ℓ) := .more .here (.gets hs ha')
        have hc := hab.common
        refine .inl ⟨(a, o), g, m, (a', o), .here, ⟨k, hs⟩, hL.going_asks hg, ⟨g, k, hs, ha', common_leaves hc hmove, rfl⟩, ℓ, n, ⟨hc.reach.trans P hmove, fun r hr => (hc.runs r hr).later hF hmove,
          hc.order, hc', ?_, hc.left.later hL (fun _ h => h) (fun _ _ h => h) hn, hc.kept⟩, ?_⟩
        · have hfns : fns a' = fns a := by
            obtain ⟨hnow, l', _, rfl⟩ := needs_now hs
            obtain ⟨g'', _, rfl⟩ := Option.map_eq_some_iff.1 ha'
            obtain ⟨now, b⟩ := a
            simp only at hnow; subst hnow; rfl
          have := hc.calls.later hL (ℓ' := ℓ) (made' := o.made) (fun _ h => h) (fun _ _ h => h) (fun t ht => later_has hF hmove ht) hn
          show CallsOK L mem P near ℓ o.made _ n (fns a') _ _
          rw [hfns]; exact this
        · obtain ⟨hnow, l', hl', rfl⟩ := needs_now hs
          obtain ⟨g'', _, rfl⟩ := Option.map_eq_some_iff.1 ha'
          obtain ⟨now, b⟩ := a
          simp only at hnow; subst hnow
          rcases hab.where_ with hw | hw
          · exact .inl hw
          · exfalso
            cases hw with
            | mk reach _ _ steps _ plugged => cases plugged with
              | above => exact hfine.asks reach steps rfl hl'
  · obtain ⟨ℓ, m, hab⟩ := hab
    obtain ⟨a, o⟩ := a
    have hst := step_both hL hF (P := P) hab.common.conf
    rw [show step P b.1 = _ from hs] at hst
    cases hst with
    | stops hs => exact stop hs

end

end ReactCompiler.Blocks
