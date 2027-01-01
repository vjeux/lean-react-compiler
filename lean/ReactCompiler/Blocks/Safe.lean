import ReactCompiler.Blocks.Count

/-!
# Functions that remember are safe

`safe` puts the steps together: when the blocks of a program are fine (`Fine`), and React's count finds the right caches (`Counts`), what the program does when it remembers its blocks is
what it can do when objects may be reused.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {g₀ : M.Going} {R : React M} {render : M.Fn → Bool}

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

/-- A function without blocks has nothing in its cache. -/
theorem empty_cache {x : Track mem} {m : L.Match} {d : Conf (Tree.form M)} {k : Named M} (hc : Common L F P g₀ x m (d, k)) {f : M.Fn} {p : At M} {w : M.World}
    {b : List (Layer (Tree.form M))} {κ : Cache M} {κs : List (Cache M)} (hd : d = ⟨.function f p w, b⟩) (hk : k.now = κ :: κs) (ha : asks (P f) = false) : κ = .empty := by
  subst hd
  obtain ⟨⟨c, o⟩, ℓ⟩ := x
  have hconf := hc.conf
  have hcalls := hc.calls
  simp only at hconf hcalls
  rw [hk] at hcalls
  cases hconf with
  | @function _ q _ u _ b' _ hp hw hu hb =>
    generalize hcs : o.calls = cs at hcalls
    have hcalls : CallsOK L mem P ℓ o.made u m ((f, q) :: layerFns b') cs (κ :: κs) := hcalls
    cases hcalls with
    | cons hcall =>
      funext i
      show κ i = none
      cases he : κ i with
      | none => rfl
      | some e =>
        obtain ⟨r, hr, _, hf, _⟩ := hcall.entries i e he
        have := (hc.runs r hr).code
        rw [show r.f = f from hf] at this
        exact absurd (asks_blocks.2 (List.ne_nil_of_mem this)) (by rw [ha]; exact nofun)

/-- A call that asks begins in both runs, and in the first one it is on the list of the component with this ticket. -/
theorem call_asked (hL : L.Lawful) (hrender : ∀ f, asks (P f) = true → render f = true) {m : L.Match} {c d c' : Conf (Tree.form M)} (hc : ConfBoth L F m c d) (hs : step P c = .next c')
    {l : List (M.World × List M.Fn)} {K : Caches M} {k : Named M} (h : Counted L P R.component l (names c) K k) {g : M.Going} {f : M.Fn} {vs : List M.Value} {w : M.World}
    (hn : d.now = .instr g) (hg : M.step g = .calls f vs w) (ha : asks (P f) = true) : Asked L P (rendered R.component render c l) f (K.ticket R d.below w) := by
  have hnames := names_eq hc
  cases hc with
  | function => cases hn
  | @instr g' _ b b' hgo hu hb =>
    cases hn
    have hst := hL.step hgo
    rw [hg] at hst
    simp only [step] at hs
    generalize hg' : M.step g' = y at hst
    cases hst with
    | stops => rw [hg'] at hs; cases hs
    | @calls n _ us _ u _ _ _ hw _ =>
      have hrun : running R.component b' = running R.component b := by rw [running_names (g := g), running_names (g := g'), hnames]
      obtain ⟨v, hs, tl, hl, hv, hn⟩ := ticket_asked (R := R) (render := render) h hrun hg' hw
      exact asked_last (hrender f ha) ha hl hv hn

section
variable (hL : L.Lawful) (hF : F.Lawful) (hS : L.Sweeps mem) (hP : Setup P) (hfine : Fine P F g₀) (hrender : ∀ f, asks (P f) = true → render f = true)
  (hnear : ∀ {m n u u' w w'}, L.world m u u' → L.world n w w' → (R.near u w ↔ R.near u' w')) (hcounts : Counts P mem R render g₀)
include hL hF hS hP hfine hrender hnear hcounts

/-- spec 002 FR2, spec 001 FR2: a program whose blocks are fine is safe when it remembers them: whatever it does then, it can do as it is written when objects may be reused. React
can give any cache that an earlier call with the same ticket has left, and can throw them away at any time. -/
theorem safe (hwhole : F.whole g₀) : Safe mem L g₀ P (remembering R P Eq) := by
  refine ⟨?_, remembering_moves R P Eq⟩
  have stop {c : Conf (Tree.form M)} {o : Past mem} (h : step P c = .stopped) : (reusing mem P).MayStop (c, o) := ⟨(c, o), .here, (c, o), .nothing, h⟩
  refine .of_states (A := reusing mem P) (B := remembering R P Eq)
    (fun a b => ∃ ℓ m k l, Beside L F P g₀ (a, ℓ) m (b.1, k) ∧ Renders P R.component render g₀ a l ∧ Counted L P R.component l (names a.1) b.2 k) (fun _ => 0) ?_ (fun {a b b'} hab hn => ?_)
    (fun {a b s} hab hs => ?_) (fun {a b h y b'} hab hw hg => ?_) (fun {a b} hab hs => ?_)
  · obtain ⟨m, hm⟩ := hL.self g₀
    exact ⟨[], m, {}, [], ⟨⟨.here, fun _ h => (by cases h), .nil, .instr hm hwhole .nil, .nil, fun _ _ h => h.elim, fun _ h => h.elim⟩, .inl fun _ h => by cases h⟩, .start,
      .nil, fun _ _ h => h.elim, fun h => by cases h⟩
  · obtain ⟨ℓ, m, k, l, hab, hl, hcount⟩ := hab
    obtain ⟨a, o⟩ := a
    obtain ⟨d, K⟩ := b
    obtain ⟨d', K'⟩ := b'
    rcases hn with ⟨κ, hgives, hstep, rfl⟩ | ⟨t, κ, now, hk, hskip, rfl⟩
    · have hst := step_both hL hF (P := P) hab.common.conf
      rw [show step P d = _ from hstep] at hst
      cases hst with
      | stops hs => exact .inr (.inr (stop hs))
      | @next c' _ _ hs _ _ =>
        have hl' := Renders.writes hl (.inl hs) (common_leaves hab.common (y := ((c', _), ℓ)) (.more .here (.step hs)))
        have hgives' : k.Gives d κ := fun g hg f vs w hcall => by
          rcases hgives g hg f vs w hcall with h | ⟨ha, u, hleft, hn⟩
          · exact .inl h
          · rcases hcount.left _ _ hleft with h | ⟨f', hasked, hleft'⟩
            · exact .inl h
            · have hasked' := call_asked hL hrender hab.common.conf hs hcount hg hcall ha
              rw [← gives_named hnear hcounts hl' hasked' (hasked.grows rendered_grows) hn]
              exact .inr hleft'
        rcases beside_step hL hF hP hfine hab hgives' hstep with ⟨⟨⟨c'', o'⟩, ℓ'⟩, n, ⟨h₁, h₂, h₃⟩, hab'⟩ | hs
        · simp only at h₁ h₂ h₃
          subst h₃
          exact .inl ⟨(c'', _), ⟨_, ⟨(a, o), .nothing, h₁, h₂, rfl⟩, .here⟩, ℓ', n, k.after κ d, _, hab', .writes hl (.inl h₁) h₂,
            counted_step hL hF hrender hab.common.conf h₁ hcount fun f p w b κ₀ κs hd hk ha => empty_cache hab.common hd hk ha⟩
        · exact .inr (.inr (stop hs))
    · obtain ⟨know, kleft⟩ := k
      have hnow := hcount.now
      simp only at hk hnow
      rw [hk] at hnow
      generalize names a = fs at hnow
      cases hnow with
      | cons =>
        obtain ⟨⟨a', ℓ'⟩, n, hplus, hthrough, hnames, hab'⟩ := beside_skip hL hF hS hP hfine hab hskip
        obtain ⟨l', hl', hstill⟩ := through_still hthrough hl
        refine .inl ⟨a', hplus, ℓ', n, _, l', hab', hl', ?_⟩
        rw [show names a'.1 = names a from hnames]
        exact hcount.still hstill
  · obtain ⟨ℓ, m, k, l, hab, hl, hcount⟩ := hab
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
  · obtain ⟨ℓ, m, kn, rs, hab, hrs, hcount⟩ := hab
    obtain ⟨a, o⟩ := a
    obtain ⟨d, κ⟩ := b
    obtain ⟨d', κ'⟩ := b'
    have hst := step_both hL hF (P := P) hab.common.conf
    obtain ⟨g', l, hl, hx, rfl⟩ := hg
    obtain ⟨_, hw⟩ := hw
    obtain rfl : g' = h := by rw [hl] at hw; cases hw; rfl
    simp only at hst
    rw [hl] at hst
    cases hst with
    | stops hs => exact .inr (stop hs)
    | @needs g _ k _ hs hg hk =>
      rcases hk y with ⟨_, hn⟩ | ⟨a', d'', n, ha', hd', hn, hc'⟩
      · rw [hn] at hx; cases hx
      · rw [hd'] at hx; cases hx
        have hmove : Later P ((a, o), ℓ) ((a', o), ℓ) := .more .here (.gets hs ha')
        have hc := hab.common
        obtain ⟨hnow, l', hl', rfl⟩ := needs_now hs
        obtain ⟨g'', _, rfl⟩ := Option.map_eq_some_iff.1 ha'
        obtain ⟨now, b⟩ := a
        simp only at hnow; subst hnow
        have hafter : o.after P ⟨.instr g, b⟩ = o := by simp only [Past.after, hl']
        have hrendered : rendered R.component render (⟨.instr g, b⟩ : Conf (Tree.form M)) rs = rs := rendered_no fun _ _ _ _ hn he => by cases hn; rw [hl'] at he; cases he
        have hrs' := Renders.writes hrs (.inr ⟨g, _, y, hs, ha'⟩) (common_leaves hc hmove)
        rw [hafter, hrendered] at hrs'
        refine .inl ⟨(_, o), g, m, (_, o), .here, ⟨_, hs⟩, hL.going_asks hg, ⟨g, _, hs, ha', common_leaves hc hmove, rfl⟩, ℓ, n, kn, rs, ⟨⟨hc.reach.trans P hmove,
          fun r hr => (hc.runs r hr).later hF hmove, hc.order, hc', ?_, hc.left.later hL (fun _ h => h) (fun _ _ h => h) hn, hc.kept⟩, ?_⟩, hrs', hcount⟩
        · exact hc.calls.later hL (ℓ' := ℓ) (made' := o.made) (fun _ h => h) (fun _ _ h => h) (fun t ht => later_has hF hmove ht) hn
        · rcases hab.where_ with hw | hw
          · exact .inl hw
          · exfalso
            cases hw with
            | mk reach _ _ steps _ plugged => cases plugged with
              | above => exact hfine.asks reach steps rfl hl'
  · obtain ⟨ℓ, m, k, l, hab, hl, hcount⟩ := hab
    obtain ⟨a, o⟩ := a
    obtain ⟨d, K⟩ := b
    have hst := step_both hL hF (P := P) hab.common.conf
    simp only at hst
    rcases hs with hs | ⟨g, f, vs, w, hn, hg, ha, hno⟩
    · rw [show step P d = _ from hs] at hst
      cases hst with
      | stops hs => exact stop hs
    · have hd : step P d = .next ⟨.function f ((Tree.form M).enter (P f) vs) w, .instr g :: d.below⟩ := by
        obtain ⟨now, b⟩ := d
        simp only at hn; subst hn
        simp only [step, hg]
      rw [hd] at hst
      cases hst with
      | stops hs => exact stop hs
      | @next c' _ _ hs _ _ =>
        have hl' := Renders.writes hl (.inl hs) (common_leaves hab.common (y := ((c', _), ℓ)) (.more .here (.step hs)))
        exact absurd (not_refused hnear hcounts hl' (call_asked hL hrender hab.common.conf hs hcount hn hg ha)) hno

end

end ReactCompiler.Blocks
