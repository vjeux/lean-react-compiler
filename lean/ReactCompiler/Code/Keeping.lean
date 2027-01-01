import Facts.Calls
import Facts.Relate
import ReactCompiler.Code.Meaning

/-!
# A step that doesn't look at what cells keep to themselves

`goOn` stops where a step looks at what belongs to a function of the program alone. Where it goes on, it's the machine's own step (`goOn_machine`). So all that is proved of the machine's steps
holds for these, too.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts

/-- Every cell is where it is, and nothing is unknown. But the run that goes along may go on where the other one refuses something. -/
def still {S : Sorts} : Filling S := { (Filling.same : Filling S) with both := false, pure := nofun }

section
variable {S : Sorts}

theorem still_val (v : Val S) : still.val v = v := (Filling.val_congr (F := still) (G := Filling.same) rfl rfl rfl v).trans (Filling.same_val v)
theorem still_vals (vs : List (Val S)) : vs.map still.val = vs := map_same still_val vs
theorem still_fields (fs : List (Name × Val S)) : still.fields fs = fs := map_same (fun p => by rw [still_val]) fs
theorem still_lang (v : LanguageValue S) : still.lang v = v := by unfold Filling.lang; exact LanguageValue.same (still_val v.val)
theorem still_key (k : Key S) : still.key k = k := by cases k <;> rfl
theorem still_property (p : Ecma.Property S) : still.property p = p := by cases p <;> simp only [Filling.property, still_lang]
theorem still_binding (b : Binding S) : still.binding b = b := by cases b <;> simp only [Filling.binding, still_lang, still_val]
theorem still_frame (f : Frame S) : still.frame f = f := (Filling.frame_congr (F := still) (G := Filling.same) rfl rfl rfl f).trans (Filling.same_frame f)

end

section
variable {M : Model} {H : HostOps M}

theorem answer_still {Store : Type} : ∀ x : Option (Except Name (Val M.toSorts × Store)), AnswerFilled (S := M.toSorts) still Eq x x
  | none => .none
  | some (.error _) => .error
  | some (.ok (v, σ)) => by
    have h : AnswerFilled still Eq (some (.ok (v, σ))) (some (.ok (still.val v, σ))) := .ok rfl
    rwa [still_val] at h

theorem fills_still : Fills M still Eq where
  kind r h := by rw [h]; rfl
  field r f h _ := by rw [h, still_val]; rfl
  fields r h _ := by rw [h, still_fields]; rfl
  elems r h := by rw [h, still_vals]; rfl
  prop r k h _ := by
    rw [h, still_key]
    show M.prop _ r k = _
    cases M.prop _ r k with
    | none => rfl
    | some p => exact congrArg some (still_property p).symm
  propKeys r h _ := by rw [h, map_same still_key]; rfl
  props r h _ := by rw [h, map_same fun p => by rw [still_key, still_property]]; rfl
  binding r n h _ := by
    rw [h]
    show M.binding _ r n = _
    cases M.binding _ r n with
    | none => rfl
    | some b => exact congrArg some (still_binding b).symm
  bindings r h _ := by rw [h, map_same fun p => by rw [still_binding]]; rfl
  suspended r h := by rw [h, map_same still_frame]; rfl
  alloc_ref k fs h := by rw [h, still_fields]; rfl
  alloc k fs h := by rw [h, still_fields]
  alloc_alone _ _ _ := rfl
  setField r f v h _ := by rw [h, still_val]; rfl
  setElems r vs h _ := by rw [h, still_vals]; rfl
  extend r other vs h _ := by rw [h, still_vals]; rfl
  setElem r i v h _ := by rw [h, still_val]; rfl
  push r v h _ := by rw [h, still_val]; rfl
  removeFirst r h _ := by rw [h]; rfl
  setProp r k p h _ _ := by rw [h, still_key, still_property]; rfl
  removeProp r k h _ := by rw [h, still_key]; rfl
  setBinding r n b h _ := by rw [h, still_binding]; rfl
  removeBinding r n h _ := by rw [h]; rfl
  setSuspended r fs h _ := by rw [h, map_same still_frame]; rfl
  implementation what args h _ _ := by rw [h, still_vals]; exact answer_still _

theorem host_still (H : HostOps M) : HostGoes H H (fun _ _ => Eq) still Eq SameHost := by
  rintro a args σ _ s _ k _ rfl ⟨rfl, rfl⟩
  rw [still_vals]
  generalize H.op a args (k + 1) σ s = x
  cases x with
  | value v σ s =>
    have h : AnswersAlike (Choice' := H.Choice) (Choice := H.Choice) Eq still Eq (SameHost (k + 1) (k + 1)) (.value v σ s) (.value (still.val v) σ s) := .value rfl ⟨rfl, rfl⟩
    rwa [still_val] at h
  | call a args σ s =>
    have h : AnswersAlike (Choice' := H.Choice) (Choice := H.Choice) Eq still Eq (SameHost (k + 1) (k + 1)) (.call a args σ s) (.call a (args.map still.val) σ s) := .call rfl ⟨rfl, rfl⟩
    rwa [still_vals] at h
  | choose f =>
    refine .choose fun ch x hx => ?_
    cases hx
    cases h : f ch with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q =>
      obtain ⟨v, σ, s⟩ := q
      exact .inr ⟨v, σ, σ, s, s, rfl, by rw [still_val], rfl, rfl, rfl⟩
  | stop why => exact .stop fun _ => rfl

theorem under_still (c : Config M H) : Under still Eq SameHost c c where
  frames := (map_same still_frame _).symm
  context := (map_same (fun _ => rfl) _).symm
  agent := rfl
  store := rfl
  host := ⟨rfl, rfl⟩

theorem eq_of_still {c d : Config M H} (h : Under still Eq SameHost c d) : d = c := by
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  obtain ⟨gs, dx, bg, τ, t, k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hk, hh⟩ := h
  simp only at hf hc ha hR hk hh
  rw [map_same still_frame] at hf
  have hc := hc.trans (map_same (fun _ => rfl) cx)
  subst hf hc ha hR hk hh
  rfl

/-- Nothing that is known here is wrong. -/
theorem still_knows (σ : M.Store) : (still : Filling M.toSorts).Knows (keeping σ) where
  known _ _ := rfl
  has _ _ h := by cases h
  made _ _ _ _ h := by cases h
  marks _ := rfl
  secret _ h := by cases h

/-- A step that leaves out what the cells keep to themselves is the machine's own one, unless it stops. -/
theorem step_keeping (P : Machine.Program) (σ : M.Store) (c : Config M H) : (∃ why d, (keeping σ).step P H c = .stop why d) ∨ (keeping σ).step P H c = Machine.step P H c := by
  have goes := step_goes P fills_still (still_knows σ) (host_still H) (fun ⟨h, h'⟩ => ⟨congrArg (· + 1) h, h'⟩) (under_still c) nofun
  cases hx : (keeping σ).step P H c with
  | next c' => obtain ⟨d, hd, hu⟩ := goes.next _ hx; exact .inr (by rw [hd, eq_of_still hu])
  | done v c' => obtain ⟨d, hd, hu⟩ := goes.done _ _ hx; exact .inr (by rw [hd, eq_of_still hu, still_val])
  | stop why c' => exact .inl ⟨why, c', rfl⟩
  | needs c' f =>
    obtain ⟨d, g, hd, hu, hg⟩ := goes.needs _ _ hx
    refine .inr ?_
    rw [hd, eq_of_still hu]
    refine congrArg (StepResult.needs c') (funext fun ch => ?_)
    rcases hg ch ch rfl with ⟨h₁, h₂⟩ | ⟨c₁, d₁, h₁, h₂, hu₁⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, eq_of_still hu₁]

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

/-- Neither of the closest two below is the operator of a script, or a direct `eval`. -/
theorem calm_spec (h : isCalm below = true) : isRunning n%"ParseJSON" below = false ∧ ∀ f ∈ below.take 2, ∀ a pc L d, f = .alg a pc L d →
    Nat.beq a n%"ApplyStringOrNumericBinaryOperator" = false ∧ Nat.beq a n%"PerformEval" = false := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨by simpa using h₁, fun f hf a pc L d e => ?_⟩
  have := List.all_eq_true.1 (show List.all _ _ = true from h₂) f hf
  subst e
  simpa [List.any_cons, List.any_nil] using this

theorem says_other (x : Name) (name : Option Name) {f : Frame M.toSorts} (h : ∀ a pc L d, f = .alg a pc L d → Nat.beq a n%"PerformEval" = false) : says P n%"PerformEval" x name f = false := by
  cases f with
  | resumed => rfl
  | alg a pc L d => unfold says; simp only [h a pc L d rfl]

/-- A question that the activations outside settle has the same answer with others below them, when these are calm. -/
theorem settles_sees (calm : isCalm below = true) {fs : List (Frame M.toSorts)} : ∀ {q : Asked}, settles fs q = true → Sees P fs P (fs ++ below) q
  | .node, _ => fun _ => node_over
  | .json, _ => by
    show isRunning _ (fs ++ below) = isRunning _ fs
    induction fs with
    | nil => exact (calm_spec calm).1
    | cons f fs ih => cases f with
      | resumed => exact ih rfl
      | alg a pc L d => rw [List.cons_append]; unfold isRunning; rw [ih rfl]
  | .operator, _ => fun cx ag => by
    rcases fs with _ | ⟨f, fs⟩
    · rcases below with _ | ⟨f, below⟩
      · rfl
      · cases f with
        | resumed => rfl
        | alg a pc L d =>
          show Prim.isOperator ⟨P, .alg a pc L d :: below, cx, ag⟩ = _
          unfold Prim.isOperator
          simp only [((calm_spec calm).2 _ (by simp) a pc L d rfl).1]
    · cases f <;> rfl
  | .strictEval, _ => by
    rcases fs with _ | ⟨f, fs⟩
    · rcases below with _ | ⟨f, below⟩
      · rfl
      · exact says_other _ _ fun a pc L d e => ((calm_spec calm).2 f (by simp) a pc L d e).2
    · rfl
  | .directEval, _ => by
    show isDirectEval P (fs ++ below) = isDirectEval P fs
    have second (f : Frame M.toSorts) {g : Frame M.toSorts} {rest : List (Frame M.toSorts)} (h : ∀ a pc L d, g = .alg a pc L d → Nat.beq a n%"PerformEval" = false) :
        isDirectEval P (f :: g :: rest) = false := by
      cases f with
      | resumed => rfl
      | alg a pc L d => unfold isDirectEval; simp only [says_other n%"direct" (some n%"direct-eval") h]; cases Nat.beq a n%"ParseText" <;> rfl
    rcases fs with _ | ⟨f, _ | ⟨g, fs⟩⟩
    · rcases below with _ | ⟨f, _ | ⟨g, below⟩⟩
      · rfl
      · cases f <;> rfl
      · exact second f fun a pc L d e => ((calm_spec calm).2 g (by simp) a pc L d e).2
    · rcases below with _ | ⟨g, below⟩
      · rfl
      · refine (second f fun a pc L d e => ((calm_spec calm).2 g (by simp) a pc L d e).2).trans ?_
        cases f <;> rfl
    · cases f <;> rfl
  | .sorted, h | .copied, h => isSortingFor_over _ fs h
  | .joined, h | .caught, h | .garbage, h => by cases h

theorem settled_sees (calm : isCalm below = true) {H : HostOps M} {c : Config M H} (h : isSettled P c = true) (q : Asked) (hq : nextAsks P c q = true) :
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
  exact settles_sees calm h

end

section
variable {M : Model} {H : HostOps M}

theorem outer_over (c : Config M H) : (outer c).over (inner c) = c := by
  unfold outer inner Config.over
  simp only [List.takeWhile_append_dropWhile]

/-- spec 002 FR3: where a step outside goes on, it's the machine's own step, with the activations of the instruction below it. -/
theorem goOn_machine {P : Machine.Program} (plain : IsPlain P) {σ : M.Store} {c : Config M H} (h : goOn (keeping σ) P c ≠ .stops) : goOn (keeping σ) P c = machine P c := by
  unfold goOn at h ⊢
  cases hf : isFull c || !isSettled P (outer c) || !isCalm (inner c) with
  | true => rw [hf] at h; exact absurd rfl h
  | false =>
    rw [hf] at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
    obtain ⟨⟨full, settled⟩, calm⟩ := hf
    simp only at h ⊢
    unfold machine
    rw [full, step_nothing plain c]
    simp only
    have over := step_seen (below := inner c) (.refl P) (c := outer c) (returnsTo (outer c).frames 0) (settled_sees calm settled)
    rw [(outer c).onto_over, outer_over] at over
    rcases step_keeping P σ (outer c) with ⟨why, d, e⟩ | e
    · rw [e] at h; exact absurd rfl h
    rw [e] at h ⊢
    generalize Machine.step P H c = y at over ⊢
    cases hx : Machine.step P H (outer c) with
    | stop => rw [hx] at h; exact absurd rfl h
    | next d => rw [hx] at over; cases over with | next hd => show Progress.next (d.over _) = _; rw [← hd, d.onto_over]; rfl
    | done v d => rw [hx] at over; cases over with | done => rfl
    | needs d k =>
      rw [hx] at over
      cases over with
      | needs hg hd =>
        refine congrArg Progress.needs (funext fun x => ?_)
        rw [hg]
        cases hk : k x with
        | none => rfl
        | some d' => exact congrArg some ((d'.onto_over _).symm.trans (congrArg (d'.onto · (inner c)) (hd x d' hk)))

end

end ReactCompiler.Code
