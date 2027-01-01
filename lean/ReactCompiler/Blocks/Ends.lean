import ReactCompiler.Blocks.Marks

/-!
# A render goes on after its instruction

`marked_top`: when an instruction of a render has ended, the guide is right for the code that is left, with the new marks. `marked_settled`: what an earlier region has made is as it was.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool}

theorem Fixed.later {x y : State (F := Tree.form M) mem} {t : mem.Ref} (h : Fixed P x t) (hl : After P x y) : Fixed P y t := fun z hz => h z (by
  induction hz with
  | here => exact hl
  | more _ hs ih => exact ih.more hs)


/-- What is known at the place of an instruction of a render. -/
theorem operands {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {op : M.Op} {args targets : List Place} {k : Kind}
    {around : List (Frame M.Op M.Ask)} {v : Vars M} {vs : List M.Value} {w₀ : M.World} {y : State (F := Tree.form M) mem}
    (top : TopAt P G role render κ here sites n f (.inside (.value (.action (.op op args k targets))) around v) w₀ y) (hread : v.read (args.map Place.decl) = some vs)
    (hG : ∀ b ∈ regionIds (P f), b ∈ (G f).holds 1) :
    Fits (G f) (role f (.op op args k targets)) here.region (reaches (G f) args) ∧ ∀ t, Reach mem w₀ vs t → Allowed κ (reaches (G f) args) t := by
  have hok : actionOK (G f) (role f) here (.op op args k targets) = true := top.seen.1.1.1
  have hfit := fits_of_ok hok
  have read {a : Place} (ha : a ∈ args) {u : M.Value} (hu : v a.decl = some u) : Reached mem κ w₀ (hasIn (G f) a) u :=
    VarsOK.read top.seen.2.1 (fun h => top.got a (List.mem_filter.2 ⟨ha, h⟩)) hu
  refine ⟨hfit, fun t ht => reach_allowed top.heap hfit.closed hG (fun u hu => ?_) ht⟩
  obtain ⟨x, hx, hv⟩ := read_mem hread u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact (read ha hv).mono fun _ h b hb => List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, h.2 b hb⟩)

section
variable (hF : F.Lawful) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ w' : M.World}
  {y x' : State (F := Tree.form M) mem} {o : Past mem} {e : End M.Value} (top : TopAt P G role render κ here sites { n with now := none } f p w₀ y) (hruns : turn p = .runs op vs)
  (E : Went P render role κ n f p vs w₀ y o w') (hG : ∀ b ∈ regionIds (P f), b ∈ (G f).holds 1)
include hF top hruns E hG

omit hF in
/-- What an instruction that calls no hook has changed is of its own region. One that gets no object of this render has changed nothing. -/
theorem changed_mark (hh : (roleAt role f p).isHook = false) {t : mem.Ref} (ht : mem.Has w₀ t) (hne : mem.cell w' t ≠ mem.cell w₀ t) :
    κ t = some here.region ∧ changes (roleAt role f p) = true ∧ here.region ≠ 0 ∧ here.region ≠ 1 := by
  obtain ⟨hown, hplain⟩ := E.changes hh ht hne
  cases hk : κ t with
  | none => exact absurd (E.kept ht (top.fixed hown hk)) hne
  | some b =>
    obtain ⟨args, k, targets, around, v, rfl, hread⟩ := runs_place hruns
    obtain ⟨hfit, hr⟩ := operands top hread hG
    have hg : Given κ w₀ vs t := Classical.byContradiction fun h => hne (E.stays.others t ht h)
    have hreach := hg.resolve_left (by rw [hk]; exact nofun)
    have hin := hr t hreach b hk
    -- an element gives its operands to React, and nobody changes them after that
    have hshows : roleAt role f (.inside (.value (.action (.op op args k targets))) around v) ≠ .shows := fun h => hne (E.given (.inl h) t hown hreach).1
    have hrole : roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = role f (.op op args k targets) := rfl
    rw [hrole] at hplain hshows hh ⊢
    generalize role f (.op op args k targets) = r at hfit hplain hshows hh ⊢
    cases r with
    | tells | makes | closes | captures => cases hplain
    | hook | lends => cases hh
    | shows => exact absurd rfl hshows
    | reads | computes => rw [hfit.closes (by simp)] at hin; cases hin
    | calls | converts => have h := hfit.calls (by simp) b hin; exact ⟨congrArg some h.1, rfl, h.2⟩

/-- What a region has made that is over stays as it is, and keeps its mark or is nobody's to change. -/
theorem marked_settled {t : mem.Ref} {b : Nat}
    (hk : κ t = some b) (hb : b ∉ placeRegions here sites p ∨ b = 0 ∨ b = 1) (hl : b ∉ (G f).lent) : mem.cell w' t = mem.cell w₀ t ∧
      (marked κ here.region (roleAt role f p) vs w₀ w' t = some b ∨ Soon P y t) := by
  have ht := top.heap.there hk
  have hnew : ¬mem.New w₀ w' t := fun h => h.1 ht
  have hown : n.own t := top.own hk
  obtain ⟨args, k, targets, around, v, rfl, hread⟩ := runs_place hruns
  obtain ⟨hfit, hr⟩ := operands top hread hG
  by_cases hreach : Reach mem w₀ vs t
  · by_cases hg : roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = .shows ∨ roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = .hook
    · exact (E.given hg t hown hreach).imp_right .inr
    · have hlends : roleAt role f (.inside (.value (.action (.op op args k targets))) around v) ≠ .lends := fun h => hl (hfit.lends h b (hr t hreach b hk))
      have hh : (roleAt role f (.inside (.value (.action (.op op args k targets))) around v)).isHook = false ∧
          frees (roleAt role f (.inside (.value (.action (.op op args k targets))) around v)) = false := by
        generalize roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = r at hg hlends
        cases r <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd (.inl rfl) hg
          | exact absurd (.inr rfl) hg
          | exact absurd rfl hlends
      refine ⟨Classical.byContradiction fun hne => ?_, .inl ?_⟩
      · obtain ⟨he, _, h0, h1⟩ := changed_mark top hruns E hG hh.1 ht hne
        rw [hk] at he; cases he
        rcases hb with hb | hb | hb
        · exact hb List.mem_cons_self
        · exact h0 hb
        · exact h1 hb
      · rw [marked_old hnew (by rw [hh.2]; exact nofun)]; exact hk
  · refine ⟨E.stays.others t ht fun h => h.elim (by rw [hk]; exact nofun) hreach, .inl ?_⟩
    rw [marked_old hnew fun h => hreach h.2]; exact hk

end

section
variable (hF : F.Lawful) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ w' : M.World}
  {y x' : State (F := Tree.form M) mem} {e : End M.Value} (top : TopAt P G role render κ here sites { n with now := none } f p w₀ y) (hruns : turn p = .runs op vs)
  (E : Ended P render role κ n f p vs w₀ y x'.2 e w') (hG : ∀ b ∈ regionIds (P f), b ∈ (G f).holds 1)
include hF top hruns E hG

/-- After the instruction the guide is right again, with the new marks. -/
theorem marked_top (hone : ∀ b ∈ stmtsBlocks (P f).body, b.1.id ≠ 1) (hnow : n.now = some (p, vs, y)) (hyw : y.1.world mem = w₀) (hxw : x'.1.world mem = w') (hw' : mem.Whole w') (hev : Only mem.onValue (mem.Has w') e.val)
    (hrest : (roleAt role f p).isHook = false → mem.rest w' = mem.rest w₀)
    (hcomputes : roleAt role f p = .computes ∨ roleAt role f p = .converts ∨ roleAt role f p = .tells → ∀ v, e = .value v → Only mem.onValue (fun _ => False) v)

    (hcloses : roleAt role f p = .closes ∨ roleAt role f p = .captures → ∀ v, e = .value v → ∀ u ∈ vs, Only mem.onValue (Reach mem w' [v]) u)
    (hmade : roleAt role f p = .shows ∨ roleAt role f p = .closes ∨ roleAt role f p = .reads → ∀ t, mem.New w₀ w' t → Fixed P x' t) (hafter : After P y x')
    (hbegan : ∃ c, Writes P y.1 c ∧ After P (c, y.2.after P y.1) x') :
    ∃ here' sites', TopAt P G role render (marked κ here.region (roleAt role f p) vs w₀ w') here' sites' (n.done (roleAt role) x') f (after p e) w' x' ∧
      (∀ σ ∈ here' :: sites', σ ∈ here :: sites) ∧ ∀ b ∈ placeRegions here' sites' (after p e), b ∈ placeRegions here sites p := by
  have hsettled : ∀ {t}, n.own t → κ t = none → Fixed P x' t := fun ho hk => Fixed.later (top.fixed ho hk) hafter
  have hmarks : ∀ {t b}, mem.Has w₀ t → marked κ here.region (roleAt role f p) vs w₀ w' t = some b → κ t = some b := fun ht hb => (marked_some (fun h => h.1 ht) hb).1
  have hheap : HeapOK (G f) (regionIds (P f)) (marked κ here.region (roleAt role f p) vs w₀ w') w' := by
    obtain ⟨args, k, targets, around, v, hp, hread⟩ := runs_place hruns
    subst hp
    obtain ⟨hfit, hr⟩ := operands top hread hG
    exact marked_heap hF top.heap top.whole E.stays E.has hfit hr (fun hh t ht hne => have h := changed_mark top hruns E.toWent hG hh ht hne; ⟨h.1, h.2.1⟩) hrest
      (top.regions _ List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the value
  have hvalue : match e with
      | .value x => ∀ args k targets around v, p = .inside (.value (.action (.op op args k targets))) around v →
          Reached mem (marked κ here.region (roleAt role f p) vs w₀ w') w' (actionHas (G f) (role f) here (.op op args k targets)) x
      | .thrown x => Reached mem (marked κ here.region (roleAt role f p) vs w₀ w') w' (regionIds (P f)) x := by
    cases e with
    | thrown x => exact Only.mono hev fun t ht => ⟨ht, fun b hb => hheap.known hb⟩
    | value x =>
      rintro args k targets around v rfl
      obtain ⟨args', k', targets', around', v', he, hread⟩ := runs_place hruns
      cases he
      obtain ⟨hfit, hr⟩ := operands top hread hG
      refine (hF.value_only x).mono fun t ho => ⟨hev.occurs ho, fun b hb => ?_⟩
      have hg := E.value.occurs ho
      have hnone : ¬(roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = .computes ∨
          roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = .converts ∨
          roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = .tells) := fun h => (hcomputes h x rfl).occurs ho

      have hrole : roleAt role f (.inside (.value (.action (.op op args k targets))) around v) = role f (.op op args k targets) := rfl
      rw [hrole] at hnone hb
      show b ∈ actionHas (G f) (role f) here (.op op args k targets)
      simp only [actionHas]
      generalize role f (.op op args k targets) = r at hfit hnone hb
      by_cases hn : mem.New w₀ w' t
      · rw [marked_new hn] at hb
        cases r with
        | computes => exact absurd (.inl rfl) hnone
        | converts => exact absurd (.inr (.inl rfl)) hnone
        | tells => exact absurd (.inr (.inr rfl)) hnone
        | makes | captures | calls => cases hb; exact List.mem_cons_self
        | reads | closes | shows | hook | lends => cases hb
      · obtain ⟨hk, hfree⟩ := marked_some hn hb
        have hreach : Reach mem w₀ vs t := hg.resolve_right hn |>.resolve_left fun h => by rw [hk] at h; cases h
        have hin := hr t hreach b hk
        cases r with
        | computes => exact absurd (.inl rfl) hnone
        | converts => exact absurd (.inr (.inl rfl)) hnone
        | tells => exact absurd (.inr (.inr rfl)) hnone
        | makes | captures => exact List.mem_cons_of_mem _ hin
        | shows | hook | lends => exact absurd ⟨rfl, hreach⟩ hfree
        | reads | closes => rw [hfit.closes (by simp)] at hin; cases hin
        | calls => simp only; rw [(hfit.calls (by simp) b hin).1]; exact List.mem_cons_self
  -- the code that is left
  have hseen : PlaceOK (G f) (role f) (blockIds (P f)) (regionIds (P f)) (Reached mem (marked κ here.region (roleAt role f p) vs w₀ w') w') (Begun p) here sites p :=
    top.seen.mono (fun r v hv => hv.mono fun t ht => ⟨E.has t ht.1, fun b hb => ht.2 b (hmarks ht.1 hb)⟩) fun _ h => h
  have hH : ∀ σ ∈ here :: sites, Begun p σ.region := fun σ hσ b hb e => (top.fresh b hb).2 σ hσ e.symm
  obtain ⟨here', sites', hseen', hsites, hregions⟩ : GoesOn (G f) (role f) (blockIds (P f)) (regionIds (P f)) (Reached mem (marked κ here.region (roleAt role f p) vs w₀ w') w')
      (Begun p) (here :: sites) (placeRegions here sites p) (after p e) := by
    obtain ⟨args, k, targets, around, v, hp, hread⟩ := runs_place hruns
    have hv := hvalue
    subst hp
    exact after_ok (reached_allows hF _ _) hH hseen (e := e) (by
      cases e with
      | value x => exact hv args k targets around v rfl
      | thrown x => exact hv)
  -- what is known here
  have hknown : ∃ (S : Point M.Op M.Ask → List Fact → Prop) (q : Chart.At M (Point M.Op M.Ask)), Follows (role f) (P f) S ∧ Tree.Shows (after p e) q ∧
      KnownIn S (marked κ here.region (roleAt role f p) vs w₀ w') w' q := by
    obtain ⟨S, q, hS, hq, hk⟩ := top.known
    obtain ⟨args, k, targets, around, v, hp, hread⟩ := runs_place hruns
    subst hp
    have hturn : Turn.Alike _ (turn _) _ := (P f).draws.turn hq
    rw [hruns] at hturn
    generalize ht : (P f).chart.turn q = t at hturn
    cases hturn
    refine ⟨S, _, hS, (P f).draws.after hq ht e, ?_⟩
    cases hq with
    | value hv =>
      refine known_after hS hF top.whole hk ht (fun u hu => ?_) hev ⟨E.has, fun t ht hk => marked_none (fun h => h.1 ht) hk, fun hr t ht hreach => marked_free (fun h => h.1 ht) hr hreach,
        fun hr t ht => Classical.byContradiction fun hne => ?_, hcloses⟩
      · obtain ⟨x, _, hv⟩ := read_mem hread u hu
        exact (top.seen.2.1 _ u hv).1.mono fun _ h => h.1
      · have hr : isQuiet (roleAt role f (.inside (.value (.action (.op op args k targets))) around v)) = true := hr
        have := (changed_mark top hruns E.toWent hG (by generalize roleAt role f _ = r at hr; cases r <;> first | rfl | cases hr) ht hne).2.1
        exact absurd this (by generalize roleAt role f _ = r at hr; cases r <;> first | (cases hr; done) | exact nofun)
  -- what the render has made itself
  have hdone : n.done (roleAt role) x' = { n with
      now := none
      since := match roleAt role f p with | .hook | .lends => x' | _ => n.since
      own := match roleAt role f p with
        | .hook => n.own
        | .lends => fun r => n.own r ∧ ¬Reach mem w₀ vs r
        | _ => with_ mem n.own w₀ w' } := by
    simp only [Note.done, hnow]
    rw [show n.fn = f from top.fn, hyw, hxw]
    cases hr : roleAt role f p <;> rfl
  rw [hdone]
  have hmine : ∀ {t}, n.own t → mem.Has w₀ t := fun h => top.mine h
  replace hseen' := hseen'.mono (fun _ _ h => h) (H' := Begun (after p e)) fun b hb b' hb' => hb b' ((top.code.after e).2.1.subset hb')
  refine ⟨here', sites', ⟨top.fn, rfl, hseen', (top.code.after e).1, hheap, fun {t b} hb => ?_, fun {t} ho hk => ?_, fun {h t} hr hm => ?_, fun {t} ho => ?_, hw', fun b hb => ?_, ?_, ?_, hknown⟩, hsites, hregions⟩
  · simp only
    by_cases hn : mem.New w₀ w' t
    · rw [marked_new hn] at hb
      generalize roleAt role f p = r at hb
      cases r <;> first
        | (cases hb; done)
        | exact .inr hn
    · obtain ⟨hk, hfree⟩ := marked_some hn hb
      have ho := top.own hk
      generalize roleAt role f p = r at hfree
      cases r <;> first
        | exact .inl ho
        | exact ho
        | exact ⟨ho, fun h => hfree ⟨rfl, h⟩⟩
  · simp only at ho
    by_cases hn : mem.New w₀ w' t
    · rw [marked_new hn] at hk
      have hno : ¬n.own t := fun h => hn.1 (hmine h)
      cases hr : roleAt role f p with
      | shows => exact hmade (.inl hr) t hn
      | closes => exact hmade (.inr (.inl hr)) t hn
      | reads => exact hmade (.inr (.inr hr)) t hn
      | hook => rw [hr] at ho; exact absurd ho hno
      | lends => rw [hr] at ho; exact absurd ho.1 hno
      | _ => rw [hr] at hk; cases hk
    · have ho' : n.own t ∧ (roleAt role f p = .lends → ¬Reach mem w₀ vs t) := by
        cases hr : roleAt role f p <;> rw [hr] at ho <;> first
          | exact ⟨ho.resolve_right hn, nofun⟩
          | exact ⟨ho, nofun⟩
          | exact ⟨ho.1, fun _ => ho.2⟩
      by_cases hfree : frees (roleAt role f p) = true ∧ Reach mem w₀ vs t
      · obtain ⟨c, hc, hbegan⟩ := hbegan
        refine Fixed.later ((E.given ?_ t ho'.1 hfree.2).2 c hc) hbegan
        cases hr : roleAt role f p <;> rw [hr] at hfree <;> first
          | exact .inl rfl
          | exact .inr rfl
          | exact absurd hfree.2 (ho'.2 hr)
          | cases hfree.1
      · rw [marked_old hn hfree] at hk; exact hsettled ho'.1 hk
  · rcases E.made hr hm with hm | ⟨hh, hn, ht⟩
    · obtain ⟨hk, ht⟩ := top.made hr hm
      exact ⟨marked_none (fun h => h.1 ht) hk, E.has t ht⟩
    · refine ⟨(marked_new ⟨hn, ht⟩).trans ?_, ht⟩
      generalize roleAt role f p = r at hh
      cases r <;> first | rfl | cases hh
  · simp only at ho
    cases hr : roleAt role f p <;> rw [hr] at ho <;> first
      | exact ho.elim (fun h => E.has t (hmine h)) And.right
      | exact E.has t (hmine ho)
      | exact E.has t (hmine ho.1)
  · exact top.regions b (hregions b hb)
  · have hsub := (top.code.after e).2.1
    intro b hb
    obtain ⟨h₁, h₂⟩ := top.fresh b (hsub.subset hb)
    refine ⟨fun t ht => ?_, fun σ hσ => h₂ σ (hsites σ hσ)⟩
    by_cases hn : mem.New w₀ w' t
    · rw [marked_new hn] at ht
      have h1 : (1 : Nat) ≠ b.1.id := by
        have hin := (top.code.after e).1.1.subset hb
        exact fun h => hone b hin h.symm
      have hρ : here.region ≠ b.1.id := h₂ here List.mem_cons_self
      generalize roleAt role f p = r at ht
      cases r <;> simp only [newMark, Option.some.injEq] at ht <;> first
        | (cases ht; done)
        | exact h1 ht
        | exact hρ ht
    · exact h₁ t (marked_some hn ht).1
  · show After P (match roleAt role f p with | .hook | .lends => x' | _ => n.since) x'
    have hs : After P n.since x' := After.trans top.since hafter
    cases roleAt role f p <;> first | exact hs | exact .here

end

end ReactCompiler.Blocks
