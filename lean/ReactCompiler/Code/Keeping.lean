import Facts.Calls
import Facts.Relate
import ReactCompiler.Code.Meaning

/-!
# A step that doesn't look at what cells keep to themselves

`goOn` stops where a step looks at what belongs to a function of the program alone. Where it goes on, it's the machine's own step (`goOn_keeping`). So all that is proved of the machine's steps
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

/-- spec 002 FR3: where a step goes on that leaves out what the cells keep to themselves, it's the machine's own step. -/
theorem goOn_keeping {P : Machine.Program} (plain : IsPlain P) {σ : M.Store} {c : Config M H} (h : goOn (keeping σ) P c ≠ .stops) : goOn (keeping σ) P c = goOn .nothing P c := by
  unfold goOn at h ⊢
  cases hf : isFull c || !isSettled P c with
  | true => rfl
  | false =>
    rw [hf] at h
    simp only at h ⊢
    rw [step_nothing plain c]
    have goes := step_goes P fills_still (still_knows σ) (host_still H) (fun ⟨h, h'⟩ => ⟨congrArg (· + 1) h, h'⟩) (under_still c) nofun
    cases hx : (keeping σ).step P H c with
    | next c' => obtain ⟨d, hd, hu⟩ := goes.next _ hx; rw [hd, eq_of_still hu]
    | done v c' => obtain ⟨d, hd, hu⟩ := goes.done _ _ hx; rw [hd, eq_of_still hu, still_val]
    | stop why c' => rw [hx] at h; exact absurd rfl h
    | needs c' f =>
      obtain ⟨d, g, hd, hu, hg⟩ := goes.needs _ _ hx
      rw [hd, eq_of_still hu]
      refine congrArg Progress.needs (funext fun ch => ?_)
      rcases hg ch ch rfl with ⟨h₁, h₂⟩ | ⟨c₁, d₁, h₁, h₂, hu₁⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, eq_of_still hu₁]

end

end ReactCompiler.Code
