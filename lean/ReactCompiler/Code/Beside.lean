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

/-! ## What waits below makes no difference -/

section
variable {M : Model} {P : Machine.Program} {below : List (Frame M.toSorts)}

theorem isSortingFor_over (of : Name → Bool) : ∀ fs : List (Frame M.toSorts), hasSort fs = true → isSortingFor of (fs ++ below) = isSortingFor of fs
  | .alg a pc L d :: .alg b pc' L' d' :: fs, h => by
    show (match Nat.beq a n%"SortIndexedProperties" with | true => of b | false => isSortingFor of (.alg b pc' L' d' :: fs ++ below)) =
      match Nat.beq a n%"SortIndexedProperties" with | true => of b | false => isSortingFor of (.alg b pc' L' d' :: fs)
    have h : (Nat.beq a n%"SortIndexedProperties" || hasSort (.alg b pc' L' d' :: fs)) = true := h
    cases ha : Nat.beq a n%"SortIndexedProperties" with
    | true => rfl
    | false => rw [ha] at h; exact isSortingFor_over of (.alg b pc' L' d' :: fs) h
  | .alg a pc L d :: .resumed c d' :: fs, h => isSortingFor_over of (.resumed c d' :: fs) h
  | .resumed c d :: f :: fs, h => isSortingFor_over of (f :: fs) h
  | [.alg ..], h | [.resumed ..], h | [], h => by cases h

/-- A question that the activations of an instruction settle has the same answer with others below them. -/
theorem settles_sees (hj : isRunning n%"ParseJSON" below = false) {fs : List (Frame M.toSorts)} : ∀ {q : Asked}, settles fs q = true → Sees P fs P (fs ++ below) q
  | .node, _ => fun _ => node_over
  | .json, _ => by
    show isRunning _ (fs ++ below) = isRunning _ fs
    induction fs with
    | nil => exact hj
    | cons f fs ih => cases f with
      | resumed => exact ih rfl
      | alg a pc L d => rw [List.cons_append]; unfold isRunning; rw [ih rfl]
  | .operator, h => fun _ _ => by cases fs with
    | nil => cases h
    | cons f _ => cases f <;> rfl
  | .strictEval, h => by cases fs with
    | nil => cases h
    | cons => rfl
  | .directEval, h => by
    rcases fs with _ | ⟨f, _ | ⟨g, fs⟩⟩
    · cases h
    · cases h
    · cases f <;> rfl
  | .sorted, h | .copied, h => isSortingFor_over _ fs h
  | .joined, h | .caught, h | .garbage, h => by cases h

theorem settled_sees (hj : isRunning n%"ParseJSON" below = false) {H : HostOps M} {c : Config M H} (h : isSettled P c = true) (q : Asked) (hq : nextAsks P c q = true) :
    Sees P (c.frames.drop 1) P (onto (returnsTo c.frames 0) below (c.frames.drop 1)) q := by
  have e : onto (returnsTo c.frames 0) below (c.frames.drop 1) = c.frames.drop 1 ++ below := by
    rcases c.frames with _ | ⟨f, _ | ⟨g, fs⟩⟩
    · rfl
    · rfl
    · have same : returnsTo (f :: g :: fs) 0 = returnsTo (g :: fs) 0 := by cases f <;> cases g <;> rfl
      rw [same]; exact onto_over below (g :: fs)
  rw [e]
  have h := List.all_eq_true.1 h q (by cases q <;> decide)
  rw [hq] at h
  exact settles_sees hj h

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

/-- spec 002 FR3: outside of the functions, where the instruction of a graph goes on, a text in which the same is going on does the same, whatever waits below. Only JSON.parse can't be among
that, and it isn't: `go` calls no function from there. -/
theorem outside {c t : Config S.M S.H} (hF : Hides F c.store) (host : HostGoes S.H S.H (fun _ _ => Eq) F (S.moved F) HR) (lasts : Facts.GoesOn HR) (ht : Under F (S.moved F) HR c t)
    (hc : goOn (keeping c.store) S.P c ≠ .stops) {below : List (Frame S.M.toSorts)} (hj : isRunning n%"ParseJSON" below = false) :
    Beside F HR below (returnsTo t.frames 0) (goOn (keeping c.store) S.P c) (Machine.step S.P S.H (t.over below)) := by
  unfold goOn at hc ⊢
  cases hf : isFull c || !isSettled S.P c with
  | true => rw [hf] at hc; exact absurd rfl hc
  | false =>
  rw [hf] at hc
  simp only at hc ⊢
  have goes := step_goes S.P (S.fills F) hF.knows host lasts ht fun e => by rw [hF.both] at e; cases e
  have settled : isSettled S.P t = true := by rw [isSettled_moves ht.frames]; simpa using (Bool.or_eq_false_iff.1 hf).2
  have over := step_seen (below := below) (.refl S.P) (c := t) (returnsTo t.frames 0) (settled_sees hj settled)
  rw [t.onto_over] at over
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

variable (S) in
/-- The instruction of a graph goes some steps outside of the functions, and what belongs to a function still does after each. -/
inductive Walks : Config S.M S.H → Config S.M S.H → Prop where
  | here {c} : Walks c c
  | next {c c' d} (h : goOn (keeping c.store) S.P c = .next c') (own : ∀ r, isOwn c.store r = true → isOwn c'.store r = true) (hr : Walks c' d) : Walks c d

/-- spec 002 FR3: as far as the instruction of a graph goes outside of the functions, a text in which the same is going on comes, too. -/
theorem walks_beside (host : HostGoes S.H S.H (fun _ _ => Eq) F (S.moved F) HR) (lasts : Facts.GoesOn HR) {below : List (Frame S.M.toSorts)} (hj : isRunning n%"ParseJSON" below = false)
    {c d : Config S.M S.H} (h : S.Walks c d) : ∀ {t : Config S.M S.H}, Hides F c.store → Under F (S.moved F) HR c t →
    ∃ t', Facts.Comes S.P S.H (t.over below) (t'.over below) ∧ Hides F d.store ∧ Under F (S.moved F) HR d t' ∧ returnsTo t'.frames 0 = returnsTo t.frames 0 := by
  induction h with
  | here => exact fun hF ht => ⟨_, .here, hF, ht, rfl⟩
  | next h own _ ih =>
    intro t hF ht
    have := outside hF host lasts ht (by rw [h]; exact nofun) hj
    rw [h] at this
    generalize hs : Machine.step S.P S.H (t.over below) = y at this
    cases this with
    | next hu hd =>
      obtain ⟨t', hr, hF', hu', hd'⟩ := ih (hF.later own) hu
      exact ⟨t', .next hs hr, hF', hu', hd'.trans hd⟩

end Setting

end ReactCompiler.Code
