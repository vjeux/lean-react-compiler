import ReactCompiler.Code.Likeness

/-!
# A run of the graphs beside one of the text

Outside of the functions of the program both are one run: the text has the cells of the graphs, but for what belongs to a function of the program alone (`isOwn`), and below its activations are
those of the functions that wait (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

/-- Objects are elsewhere, and some cells keep fields to themselves. Nothing else is unknown. -/
structure Hides {M : Model} (F : Filling M.toSorts) (σ : M.Store) : Prop where
  unknown : ∀ r, F.unknown r = none
  marks : ∀ r, F.marks r = none
  unsaid : ∀ r s, F.unsaid r s = false
  shared : ∀ r, F.shared r = false
  stays : ∀ r, F.stays r = false
  both : F.both = false
  /-- Only what belongs to a function of the program does that. -/
  own : ∀ r, F.secret r = true → isOwn σ r = true

section
variable {M : Model} {F : Filling M.toSorts} {σ : M.Store}

theorem Hides.knows (h : Hides F σ) : F.Knows (keeping σ) where
  known r _ := h.unknown r
  has _ _ e := by cases e
  made _ _ _ _ e := by cases e
  marks r := h.marks r
  unsaid r s e := by rw [h.unsaid] at e; cases e
  shared r e := by rw [h.shared] at e; cases e
  stays r e := by rw [h.stays] at e; cases e
  secret r e := h.own r e
  both e := by rw [h.both] at e; cases e

theorem Hides.later (h : Hides F σ) {σ' : M.Store} (k : ∀ r, isOwn σ r = true → isOwn σ' r = true) : Hides F σ' := { h with own := fun r e => k r (h.own r e) }

end

namespace Setting

variable {S : Setting} {F : Filling S.M.toSorts} {HR : Nat → Nat → S.H.State → S.H.State → Prop}

/-- What the text does at a step that the graph's instruction does outside of a function, with `below` waiting below it. The last activation returns into the local `to` of what is there. -/
inductive Beside (F : Filling S.M.toSorts) (HR : Nat → Nat → S.H.State → S.H.State → Prop) (below : List (Frame S.M.toSorts)) (to : Nat) : Comes S.M S.H → StepResult S.M S.H → Prop where
  | next {d t : Config S.M S.H} (h : Under F (S.moved F) HR d t) (hd : returnsTo t.frames 0 = to) : Beside F HR below to (.next d) (.next (t.over below))
  | needs {k : S.H.Choice → Option (Config S.M S.H)} {t : Config S.M S.H} {l : S.H.Choice → Option (Config S.M S.H)}
      (h : ∀ x, (k x = none ∧ l x = none) ∨ ∃ d t', k x = some d ∧ l x = some (t'.over below) ∧ Under F (S.moved F) HR d t' ∧ returnsTo t'.frames 0 = to) :
      Beside F HR below to (.needs k) (.needs t l)
  | ends {v : Value S.M} {w : World S.M S.H} {t : Config S.M S.H} (h : ∀ fs, Under F (S.moved F) HR (w.running fs) ⟨fs.map F.frame, t.context, t.agent, t.store, t.host, t.steps⟩) :
      Beside F HR below to (.ends (.value v) w) (returnValue to below t.context t.agent t.host t.steps (F.val v) t.store)

/-- spec 002 FR3: outside of the functions, where the instruction of a graph goes on, a text in which the same is going on does the same, whatever waits below and isn't asked. -/
theorem outside {c t : Config S.M S.H} (hF : Hides F c.store) (host : HostGoes S.H S.H (fun _ _ => Eq) F (S.moved F) HR) (lasts : Facts.GoesOn HR) (ht : Under F (S.moved F) HR c t)
    (hc : goOn (keeping c.store) S.P c ≠ .stops) {below : List (Frame S.M.toSorts)} (hq : ∀ q, nextAsks S.P t q = true → quietAbout S.P below q = true) :
    Beside F HR below (returnsTo t.frames 0) (goOn (keeping c.store) S.P c) (Machine.step S.P S.H (t.over below)) := by
  unfold goOn at hc ⊢
  cases hf : isFull c with
  | true => rw [hf] at hc; exact absurd rfl hc
  | false =>
  rw [hf] at hc
  simp only at hc ⊢
  have goes := step_goes S.P (S.fills F) hF.knows host lasts ht fun e => by rw [hF.both] at e; cases e
  have over := step_over (below := below) hq
  cases hx : (keeping c.store).step S.P S.H c with
  | next x =>
    obtain ⟨t', e, hu⟩ := goes.next _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | next hd => rw [← hd, Config.onto_over]; exact .next hu rfl
  | done v x =>
    obtain ⟨t', e, hu⟩ := goes.done _ _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | done => exact .ends fun fs => ⟨rfl, hu.context, hu.agent, hu.store, hu.host⟩
  | needs x k =>
    obtain ⟨t', l, e, hu, hk⟩ := goes.needs _ _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | needs h hd =>
      refine .needs fun ch => ?_
      rcases hk ch ch rfl with ⟨h₁, h₂⟩ | ⟨d, t'', h₁, h₂, hu'⟩
      · exact .inl ⟨h₁, by rw [h, h₂]; rfl⟩
      · exact .inr ⟨d, t'', h₁, by rw [h, h₂, Option.map_some, ← hd ch t'' h₂, Config.onto_over], hu', hd ch t'' h₂⟩
  | stop => rw [hx] at hc; exact absurd rfl hc

end Setting

end ReactCompiler.Code
