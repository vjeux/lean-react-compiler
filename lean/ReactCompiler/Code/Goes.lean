import ReactCompiler.Code.Keeping

/-!
# What an instruction touches

The steps of an instruction are those of the machine, but for a few (`go`). So they get to no object either that they can't get to (`go_inside`).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

section
variable {M : Model} {H : HostOps M} {T : Ref → Prop}

/-! ## The own steps -/

theorem listed_touches (hM : CellLaws M) {σ : M.Store} {vs : List (Value M)} (hs : Shut T σ) (hv : ∀ t ∈ Holds.refs vs, T t) :
    Touches T σ (listed vs σ).2 ∧ ∀ t ∈ (listed vs σ).1.refs, AndNew T σ (listed vs σ).2 t := by
  have hn := has_alloc hM σ n%"List" []
  have h₁ : Touches T σ (M.alloc σ n%"List" []).2 := .alloc hM hs fun t ht => by cases ht
  have h₂ := Touches.setElems (T := AndNew T σ (M.alloc σ n%"List" []).2) hM h₁.shut (r := (M.alloc σ n%"List" []).1) (vs := vs) (.inr hn) fun t ht => .inl (hv t ht)
  refine ⟨h₁.trans h₂, fun t ht => ?_⟩
  cases List.mem_singleton.1 ht
  exact .inr ⟨hn.1, h₂.has _ hn.2⟩

theorem made_touches (hM : CellLaws M) : ∀ {as : List (Value M)} {T : Ref → Prop} {σ : M.Store}, Shut T σ → (∀ t ∈ Holds.refs as, T t) →
    Touches T σ (made as σ).2 ∧ ∀ t ∈ Holds.refs (made as σ).1, AndNew T σ (made as σ).2 t
  | [], _, _, hs, _ => ⟨.refl hs, fun _ h => by cases h⟩
  | a :: as, T, σ, hs, hv => by
    have ha : ∀ t ∈ a.refs, T t := fun t ht => hv t (List.mem_append_left _ ht)
    have has : ∀ t ∈ Holds.refs as, T t := fun t ht => hv t (List.mem_append_right _ ht)
    have plain (e : made (a :: as) σ = (a :: (made as σ).1, (made as σ).2)) : Touches T σ (made (a :: as) σ).2 ∧ ∀ t ∈ Holds.refs (made (a :: as) σ).1, AndNew T σ (made (a :: as) σ).2 t := by
      rw [e]
      have := made_touches hM hs has
      exact ⟨this.1, fun t ht => (List.mem_append.1 ht).elim (fun ht => .inl (ha t ht)) (this.2 t)⟩
    cases a with
    | rest vs =>
      have h₁ := listed_touches hM hs (vs := vs) fun t ht => ha t (mem_refs_vals.1 ht)
      have h₂ := made_touches hM (as := as) h₁.1.shut fun t ht => .inl (has t ht)
      refine ⟨h₁.1.trans h₂.1, fun t ht => ?_⟩
      have e := andNew_trans (T := T) h₁.1.has h₂.1.has
      rcases List.mem_append.1 ht with ht | ht
      · exact e ▸ (.inl (h₁.2 t ht) : AndNew (AndNew T _ _) _ _ t)
      · exact e ▸ h₂.2 t ht
    | _ => exact plain rfl

theorem activation_refs {P : Machine.Program} {alg : AlgId} {args : List (Value M)} {d : Nat} {f : Frame M.toSorts} (h : activation P alg args d = some f) :
    ∀ t ∈ f.refs, t ∈ Holds.refs args := by
  have pad : ∀ (vs : List (Value M)) (n : Nat), ∀ t ∈ Val.refsOfList (initialLocals.pad vs n), t ∈ Holds.refs vs := by
    intro vs
    induction vs with
    | nil =>
      intro n t ht
      obtain ⟨v, hv, ht⟩ := Val.mem_refsOfList.1 ht
      rw [show v = .absent from List.eq_of_mem_replicate hv] at ht
      cases ht
    | cons v vs ih =>
      intro n t ht
      obtain ⟨w, hw, hw'⟩ := Val.mem_refsOfList.1 ht
      rcases List.mem_cons.1 hw with rfl | hw
      · exact List.mem_append_left _ hw'
      · exact List.mem_append_right _ (ih _ t (Val.mem_refsOfList.2 ⟨w, hw, hw'⟩))
  unfold activation at h
  split at h
  · split at h
    · cases h; exact pad _ _
    · cases h
  · cases h

theorem called_refs {v : Value M} {q : Called M} (h : called? v = some q) : ∀ t ∈ Holds.refs q.captured, t ∈ v.refs := by
  unfold called? at h
  split at h
  · split at h
    · cases h
      intro t ht
      exact Val.mem_refsOfList.2 ((mem_refs_vals.1 ht |> Val.mem_refsOfList.1).imp fun v hv =>
        ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv.1)), hv.2⟩)
    · cases h
  · cases h

theorem functionOf_refs {σ : M.Store} (hs : Shut T σ) {v : Value M} (hv : ∀ t ∈ v.refs, T t) {q : Called M} (h : functionOf σ v = some q) : ∀ t ∈ Holds.refs q.captured, T t := by
  cases v with
  | obj r =>
    intro t ht
    obtain ⟨x, hx, ht⟩ := mem_cell_field (called_refs h t ht)
    exact hs (hv r (List.mem_cons_self ..)) hx t ht
  | _ => cases h

theorem together_refs {σ : M.Store} (hs : Shut T σ) {v : Value M} (hv : ∀ t ∈ v.refs, T t) : ∀ t ∈ (together σ v).refs, T t := by
  cases v with
  | list r =>
    intro t ht
    obtain ⟨x, hx, ht⟩ := mem_cell_elems (mem_refs_vals.2 ht)
    exact hs (hv r (List.mem_cons_self ..)) hx t ht
  | _ => exact hv

/-- The value that something ends with. -/
def _root_.ReactCompiler.End.what {V : Type} : End V → V
  | .value v | .thrown v => v

theorem result_refs {σ : M.Store} (hs : Shut T σ) {v : Value M} (hv : ∀ t ∈ v.refs, T t) {e : End (Value M)} (h : result σ v = some e) : ∀ t ∈ e.what.refs, T t := by
  have value {v : Value M} {b : Bool} (hv : ∀ t ∈ v.refs, T t) (h : (if b then none else some (.value v) : Option (End (Value M))) = some e) : ∀ t ∈ e.what.refs, T t := by
    cases b with
    | true => cases h
    | false => cases h; exact hv
  unfold result at h
  split at h
  · rw [refs_completion] at hv
    have hv := fun t ht => hv t (List.mem_append_left _ ht)
    split at h
    · split at h
      · cases h
      · cases h; exact hv
    · exact value (together_refs hs hv) h
  · exact value (together_refs hs hv) h

/-! ## All steps -/

variable [Holds H.State]

/-- What a step of an instruction comes to when only the objects of `T` were there. -/
def Gone (T : Ref → Prop) (c : Config M H) : Comes M H → Prop
  | .next d => (∀ r ∈ Holds.refs d.frames, AndNew T c.store d.store r) ∧ Stays T (world c) (world d)
  | .needs k => ∀ x d, k x = some d → (∀ r ∈ Holds.refs d.frames, AndNew T c.store d.store r) ∧ Stays T (world c) (world d)
  | .calls _ vs w => (∀ r ∈ Holds.refs vs, AndNew T c.store w.store r) ∧ Stays T (world c) w
  | .ends e w => (∀ r ∈ e.what.refs, AndNew T c.store w.store r) ∧ Stays T (world c) w
  | .stops => True

theorem go_inside {P : Machine.Program} (plain : IsPlain P) (hM : CellLaws M) (hA : AnswersInside M) (hH : Reach.HostKeeps H) {c : Config M H} (hf : ∀ r ∈ Holds.refs c.frames, T r) (hs : Shut T c.store) (hw : (world c).Has T) :
    Gone T c (go P c) := by
  have self : Stays T (world c) (world c) := .of_store hw (.refl hs) rfl rfl rfl
  have real : Gone T c (machine P c) := by
    unfold machine
    split
    · trivial
    · rw [step_nothing plain c]
      have := came hM hA hH (P := P) hf hs hw
      revert this
      generalize Machine.step P H c = y
      intro h
      cases y <;> exact h
  have other : Gone T c (goOn (keeping c.store) P c) := by
    by_cases h : goOn (keeping c.store) P c = .stops
    · rw [h]; trivial
    · rw [goOn_machine plain h]; exact real
  have own {T' : Ref → Prop} {σ : M.Store} (e : AndNew T σ σ = T') (t : Ref) (h : T t) : T' t := e ▸ .inl h
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact real
  · cases f with
    | resumed => exact real
    | alg a pc L n =>
      have hL : ∀ t ∈ Holds.refs L.toList, T t := fun t ht => hf t (List.mem_append_left _ (mem_refs_vals.1 ht))
      have hfs : ∀ t ∈ Holds.refs fs, T t := fun t ht => hf t (List.mem_append_right _ ht)
      have hl (i : Nat) : ∀ t ∈ (local? L i).refs, T t := fun t ht => hL t (mem_local ht)
      unfold go
      simp only
      split
      · -- begins
        have hm := made_touches hM hs hL
        split
        · next f hf' =>
          refine ⟨fun t ht => ?_, .of_store hw hm.1 rfl rfl rfl⟩
          rcases List.mem_append.1 ht with ht | ht
          · exact hm.2 t (activation_refs hf' t ht)
          · exact .inl (hfs t ht)
        · trivial
      · -- ended
        split
        · next e he => exact ⟨fun t ht => .inl (result_refs hs (hl 0) he t ht), self⟩
        · trivial
      · -- entering
        split
        · split
          · next q hq f hf' =>
            refine ⟨fun t ht => .inl ?_, self⟩
            rcases List.mem_append.1 ht with ht | ht
            · have := activation_refs hf' t ht
              simp only [Holds.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at this
              rcases this with h | h | h | h
              · exact hl 0 t h
              · exact hl 1 t h
              · cases h
              · cases h
            · exact hfs t ht
          · trivial
        · exact other
      · -- body
        split
        · next q l hq hl' =>
          split
          · trivial
          · refine ⟨fun t ht => .inl ?_, self⟩
            rw [show Holds.refs (q.captured ++ M.elems σ l) = Holds.refs q.captured ++ Holds.refs (M.elems σ l) from List.flatMap_append ..] at ht
            rcases List.mem_append.1 ht with ht | ht
            · exact functionOf_refs hs (hl 0) hq t ht
            · obtain ⟨x, hx, ht⟩ := mem_cell_elems ht
              exact hs (hl 1 l (by rw [hl']; exact List.mem_cons_self ..)) hx t ht
        · trivial
      · -- text
        split
        · trivial
        · exact other
      · exact real
      · split
        · exact real
        · exact other

/-- No object goes away. -/
theorem go_has {P : Machine.Program} (plain : IsPlain P) (hM : CellLaws M) (hA : AnswersInside M) (hH : Reach.HostKeeps H) (c : Config M H) : match go P c with
    | .next d => ∀ r, Has c.store r → Has d.store r
    | .needs k => ∀ x d, k x = some d → ∀ r, Has c.store r → Has d.store r
    | .calls _ _ w | .ends _ w => ∀ r, Has c.store r → Has w.store r
    | .stops => True := by
  have := go_inside (T := fun _ => True) plain hM hA hH (c := c) (fun _ _ => trivial) (fun _ _ _ _ => trivial) ⟨fun _ _ => trivial, trivial, fun _ _ => trivial⟩
  revert this
  generalize go P c = x
  intro h
  cases x with
  | next d => exact h.2.store.has
  | needs k => exact fun x d hx => (h x d hx).2.store.has
  | calls => exact h.2.store.has
  | ends => exact h.2.store.has
  | stops => trivial

end

end ReactCompiler.Code
