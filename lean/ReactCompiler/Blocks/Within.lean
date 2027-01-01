import ReactCompiler.Blocks.Sound

/-!
# While a block runs

`Within` compares a render in one of its blocks with what it was when the block began: no object that was there got a new mark, and all that is new is the block's or was given away.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

section
variable (P) (G : M.Fn → Guide M.Op M.Ask) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool) (F : Footing mem)

/-- In the render `f` a block of the site `σ` began at `x₀`, when the objects had the marks `κ₀`. What is given away or looked at in it is over by then. -/
structure Opens (f : M.Fn) (x₀ : State (F := Tree.form M) mem) (ns₀ : List (Note mem (Tree.form M))) (κ₀ : Marks mem) (σ : Site) (old : List Site) : Prop where
  block : σ.block = true
  known : σ.region ∈ blockIds (P f)
  out : σ.region ∉ σ.open_
  /-- The sites that the render had before. -/
  old : ∀ τ ∈ old, τ.region ≠ σ.region
  over : ∀ {t i}, κ₀ t = some i → i = σ.region ∨ i = 0 ∨ i = 1 ∨ i ∉ σ.open_ → i ∉ (G f).lent → Settled P G role render F x₀ ns₀ t

/-- While that block runs: the marks, the note and the sites of the render, beside those of the beginning. `w₁` is the world when the running instruction of the render began, or that of now. -/
structure Within (x₀ : State (F := Tree.form M) mem) (ns₀ : List (Note mem (Tree.form M))) (κ₀ : Marks mem) (n₀ : Note mem (Tree.form M)) (σ : Site) (old : List Site)
    (κ : Marks mem) (n : Note mem (Tree.form M)) (here : Site) (sites : List Site) (w₁ : M.World) : Prop where
  marks : ∀ {t}, mem.Has (x₀.1.world mem) t → κ t = κ₀ t ∨ κ t = none ∧ Settled P G role render F x₀ ns₀ t
  own : ∀ {t}, mem.Has (x₀.1.world mem) t → n.own t → n₀.own t
  since : n.since = n₀.since
  sites : ∀ τ ∈ here :: sites, τ = σ ∨ τ ∈ old
  new : ∀ {t}, mem.New (x₀.1.world mem) w₁ t → n.own t ∧ (κ t = some σ.region ∨ κ t = some 1 ∨ κ t = none)
  has : ∀ {t}, mem.Has (x₀.1.world mem) t → mem.Has w₁ t
  rest : mem.rest w₁ = mem.rest (x₀.1.world mem)

end

/-- In a block an instruction calls no hook, and what it gets to is of the block or of regions that were over before it. -/
theorem block_action {G : Guide M.Op M.Ask} {role : Action M.Op → Role} {here : Site} {op : M.Op} {args targets : List Place} {k : Kind} (hb : here.block = true)
    (h : actionOK G role here (.op op args k targets) = true) :
    (role (.op op args k targets)).isHook = false ∧ ∀ b ∈ reaches G args, (b = here.region ∨ b = 0 ∨ b = 1 ∨ b ∉ here.open_) ∧ b ∉ G.lent := by
  simp only [actionOK, Bool.and_eq_true] at h
  obtain ⟨⟨_, hr⟩, hrole⟩ := h
  constructor
  · generalize role (.op op args k targets) = r at hrole
    cases r <;> first
      | rfl
      | (simp only [hb, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hrole)
  · intro b hm
    simp only [hb, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hr
    obtain ⟨h₁, h₂⟩ := hr b hm
    exact ⟨by rcases h₁ with ((h | h) | h) | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr h)), h₂⟩

/-- Code in a block is at the site of the block. -/
theorem within_site {s : Scope M.Ask} {rest : List (Stmt M.Op M.Ask)} {around pre : List (Frame M.Op M.Ask)} {here σ : Site} {sites old : List Site} (hr : σ.region = s.id)
    (h : SiteIn here sites (pre ++ frames s rest around)) (hf : openBlocks pre = []) (hs : ∀ τ ∈ here :: sites, τ = σ ∨ τ ∈ old) (ho : ∀ τ ∈ old, τ.region ≠ σ.region) : here = σ := by
  have hb : openBlocks (pre ++ frames s rest around) = s :: openBlocks around := by
    have : openBlocks (pre ++ frames s rest around) = openBlocks pre ++ openBlocks (frames s rest around) := List.filterMap_append
    rw [this, hf]; rfl
  unfold SiteIn at h
  rw [hb] at h
  exact (hs here List.mem_cons_self).resolve_right fun h' => ho _ h' (h.2.1.trans hr.symm)

theorem done_now {role : M.Fn → At M → Role} {n : Note mem (Tree.form M)} {x : State (F := Tree.form M) mem} {p : At M} {vs : List M.Value} {y : State (F := Tree.form M) mem}
    (hn : n.now = some (p, vs, y)) (hr : (role n.fn p).isHook = false) : n.done role x = { n with now := none, own := with_ mem n.own (y.1.world mem) (x.1.world mem) } := by
  unfold Note.done
  rw [hn]
  simp only
  cases h : role n.fn p <;> first
    | rfl
    | (rw [h] at hr; cases hr)

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {f : M.Fn}

/-- A step in the block. -/
theorem within_step (hG : ∀ b ∈ regionIds (P f), b ∈ (G f).holds 1) {x₀ : State (F := Tree.form M) mem} {ns₀ : List (Note mem (Tree.form M))} {κ₀ : Marks mem}
    {n₀ : Note mem (Tree.form M)} {σ : Site} {old : List Site} (ho : Opens P G role render F f x₀ ns₀ κ₀ σ old) {s : Scope M.Ask} (hσ : σ.region = s.id)
    {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {κ κ' : Marks mem} {n n' : Note mem (Tree.form M)} {here here' : Site} {sites sites' : List Site}
    {x x' : State (F := Tree.form M) mem} (h : Within P G role render F x₀ ns₀ κ₀ n₀ σ old κ n here sites (n.last x))
    {now : Tree.Now M} {pre : List (Frame M.Op M.Ask)} {v : Vars M} (hfree : FreeAt (.inside now pre v)) (hsite : SiteIn here sites (pre ++ frames s rest around))
    (ht : Turned P G role render κ here sites n f (.inside now (pre ++ frames s rest around) v) x x' κ' n')
    (hn : Near (.inside now (pre ++ frames s rest around) v) here sites here' sites') : Within P G role render F x₀ ns₀ κ₀ n₀ σ old κ' n' here' sites' (n'.last x') := by
  have hhere : here = σ := within_site hσ hsite hfree.2.1 h.sites ho.old
  subst hhere
  have hsites : ∀ τ ∈ here' :: sites', τ = here ∨ τ ∈ old := fun τ hτ => h.sites τ (hn (fun s' body rest' around' v' e => by
      cases e
      have := hfree.1
      cases this) ho.block τ hτ)
  cases ht with
  | same hl => rw [hl]; exact ⟨h.marks, h.own, h.since, hsites, h.new, h.has, h.rest⟩
  | @ended vs op y w₀ w' top hr hnow hy hw hhas hrest =>
    have hlast : n.last x = w₀ := by simp only [Note.last, hnow]; exact hy
    rw [hlast] at h
    obtain ⟨args, k, targets, around', v', hp, hread⟩ := runs_place hr
    cases hp
    obtain ⟨hhook, hreach⟩ := block_action ho.block (show actionOK (G f) (role f) here (.op op args k targets) = true from top.seen.1.1.1)
    have hfn : n.fn = f := top.fn
    have hrole : roleAt role f (.inside (.value (.action (.op op args k targets))) (pre ++ frames s rest around) v) = role f (.op op args k targets) := rfl
    have hdone := done_now (role := roleAt role) (x := x') hnow (by rw [hfn]; exact hhook)
    have hlast' : (n.done (roleAt role) x').last x' = w' := by rw [hdone]; exact hw
    rw [hlast', hdone, hy, hw]
    obtain ⟨hfit, hrs, _⟩ := operands top hread hG
    have hold : ∀ {t}, mem.Has w₀ t → ¬mem.New w₀ w' t := fun h h' => h'.1 h
    refine ⟨fun {t} ht => ?_, fun {t} ht ho' => ?_, h.since, hsites, fun {t} ht => ?_, fun ht => hhas _ (h.has ht), ?_⟩
    · by_cases hfree' : frees (roleAt role f (.inside (.value (.action (.op op args k targets))) (pre ++ frames s rest around) v)) = true ∧ Reach mem w₀ vs t
      · rw [marked_free (hold (h.has ht)) hfree'.1 hfree'.2]
        cases hk : κ₀ t with
        | none => exact .inl rfl
        | some i =>
          rcases h.marks ht with hκ | hκ
          · refine .inr ⟨rfl, ?_⟩
            have := hreach i (hrs t hfree'.2 i (hκ.trans hk))
            exact ho.over hk this.1 this.2
          · exact .inr ⟨rfl, hκ.2⟩
      · rw [marked_old (hold (h.has ht)) hfree']; exact h.marks ht
    · exact h.own ht (ho'.resolve_right (hold (h.has ht)))
    · by_cases hnew : mem.New w₀ w' t
      · refine ⟨.inr hnew, ?_⟩
        rw [marked_new hnew]
        generalize roleAt role f (.inside (.value (.action (.op op args k targets))) (pre ++ frames s rest around) v) = r
        cases r <;> first
          | exact .inl rfl
          | exact .inr (.inl rfl)
          | exact .inr (.inr rfl)
      · have ht₀ : mem.Has w₀ t := Classical.byContradiction fun h => hnew ⟨h, ht.2⟩
        obtain ⟨h₁, h₂⟩ := h.new ⟨ht.1, ht₀⟩
        refine ⟨.inl h₁, ?_⟩
        by_cases hfree' : frees (roleAt role f (.inside (.value (.action (.op op args k targets))) (pre ++ frames s rest around) v)) = true ∧ Reach mem w₀ vs t
        · exact .inr (.inr (marked_free hnew hfree'.1 hfree'.2))
        · rw [marked_old hnew hfree']; exact h₂
    · exact (hrest hhook).trans h.rest

end

/-! ## The run of a block -/

section
variable {t : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {f : M.Fn}

theorem plugged_layers {ls ls' : List (Layer (Tree.form M))} (h : PluggedLayers t below f ls ls') :
    ∃ above now pre v, ls' = above ++ .function f (.inside now (pre ++ t) v) :: below ∧ FreeAt (.inside now pre v) := by
  induction h with
  | bottom hf => exact ⟨[], _, _, _, rfl, hf⟩
  | more _ ih => obtain ⟨above, now, pre, v, rfl, hf⟩ := ih; exact ⟨_ :: above, now, pre, v, rfl, hf⟩

theorem plugged_below {c d : Conf (Tree.form M)} (h : Plugged t below f c d) : below.length ≤ d.below.length := by
  cases h with
  | self => exact Nat.le_refl _
  | above h => obtain ⟨above, now, pre, v, rfl, _⟩ := plugged_layers h; simp only [List.length_append, List.length_cons]; omega

variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool}

/-- Where the function is, in whose block this runs. -/
theorem plugged_place {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {p : At M} {c d : Conf (Tree.form M)} {o : Past mem} {ns : List (Note mem (Tree.form M))}
    (hp : Plugged t below f c d) (hst : Stands P G role render F κ here sites n f p below.length (d, o) ns) : ∃ now pre v, p = .inside now (pre ++ t) v ∧ FreeAt (.inside now pre v) := by
  cases hp with
  | self hf => cases hst with
    | top => exact ⟨_, _, _, rfl, hf⟩
    | works h _ hk =>
      have := congrArg List.length h.conf
      simp only [List.length_append, List.length_cons] at this
      omega
  | above h =>
    obtain ⟨above, now, pre, v, rfl, hf⟩ := plugged_layers h
    cases hst with
    | top _ hk => simp only [List.length_append, List.length_cons] at hk; omega
    | @works _ _ _ _ above' b _ _ h _ hk =>
      have h₁ : above ++ .function f (.inside now (pre ++ t) v) :: below = above' ++ .function f p :: b := h.conf
      have h₂ := (List.append_inj' h₁ (by simp only [List.length_cons, hk])).2
      cases h₂
      exact ⟨now, pre, v, rfl, hf⟩

end

section
variable (P) (G : M.Fn → Guide M.Op M.Ask) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool) (F : Footing mem) (g : M.Going)

/-- At `x` the run is in the block `s` of `f` that began at `x₀`, and `c` is where the body of the block is. -/
structure Running (x₀ : State (F := Tree.form M) mem) (ns₀ : List (Note mem (Tree.form M))) (κ₀ : Marks mem) (n₀ : Note mem (Tree.form M)) (σ : Site) (old : List Site) (f : M.Fn)
    (s : Scope M.Ask) (rest : List (Stmt M.Op M.Ask)) (around : List (Frame M.Op M.Ask)) (below : List (Layer (Tree.form M))) (ℓ : List (Ran M)) (c : Conf (Tree.form M))
    (x : State (F := Tree.form M) mem) (ns : List (Note mem (Tree.form M))) : Prop where
  right : Right P G role render F g (x, ℓ) ns
  after : After P x₀ x
  settled : ∀ {t}, Settled P G role render F x₀ ns₀ t → Settled P G role render F x ns t ∧ mem.cell (x.1.world mem) t = mem.cell (x₀.1.world mem) t
  plugged : Plugged (frames s rest around) below f c x.1
  stands : ∃ κ here sites n p, Stands P G role render F κ here sites n f p below.length x ns ∧ Within P G role render F x₀ ns₀ κ₀ n₀ σ old κ n here sites (n.last x)

end

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render R g)
  (hcheck : ∀ f, render f → Passes (role f) (G f) (P f)) (hplain : ∀ f, ¬render f → stmtsBlocks (P f).body = []) {f : M.Fn} (hf : render f)
include hF K hcheck hplain hf

section
variable {x₀ : State (F := Tree.form M) mem} {ns₀ : List (Note mem (Tree.form M))} {κ₀ : Marks mem} {n₀ : Note mem (Tree.form M)} {σ : Site} {old : List Site} {s : Scope M.Ask}
  {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {ℓ : List (Ran M)} (ho : Opens P G role render F f x₀ ns₀ κ₀ σ old) (hσ : σ.region = s.id)
include ho hσ

theorem running_next {c c' : Conf (Tree.form M)} {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))}
    (h : Running P G role render F g x₀ ns₀ κ₀ n₀ σ old f s rest around below ℓ c x ns) (hc : step P c = .next c') (ha : Alive c') :
    ∃ d' ns', step P x.1 = .next d' ∧ Running P G role render F g x₀ ns₀ κ₀ n₀ σ old f s rest around below ℓ c' (d', x.2.after P x.1) ns' := by
  obtain ⟨d', hd, hp⟩ := step_plugged h.plugged hc ha
  have hr := right_writes hF K hcheck hplain h.right (.inl hd)
  have hk := right_leaves hF K hcheck h.right (.inl hd)
  obtain ⟨κ, here, sites, n, p, hst, hw⟩ := h.stands
  refine ⟨d', _, hd, hr, h.after.more (.writes (.inl hd) hk), fun ht => ⟨settled_next hF K hcheck h.right.told h.right.layered h.right.whole (h.settled ht).1 (.inl hd) hk,
    (settled_writes hF K hcheck h.right.told h.right.whole (h.settled ht).1 (.inl hd)).trans (h.settled ht).2⟩, hp, ?_⟩
  rcases stands_writes hF K hcheck h.right.told h.right.layered h.right.whole hf hst (.inl hd) (right_leaves hF K hcheck h.right (.inl hd)) with ⟨κ', here', sites', n', p', hst', ⟨ht, hn⟩, _⟩ | ⟨hlt, _⟩
  · obtain ⟨now, pre, v, rfl, hfree⟩ := plugged_place h.plugged hst
    exact ⟨κ', here', sites', n', p', hst', within_step (check_holds hcheck hf).2.2.2.1 ho hσ hw hfree (stands_site hst) ht hn⟩
  · exact absurd (plugged_below hp) (Nat.not_le.2 hlt)

theorem running_goes {k : Nat} {c e : Conf (Tree.form M)} (hs : Steps P k c e) (ha : Alive e) : ∀ {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))},
    Running P G role render F g x₀ ns₀ κ₀ n₀ σ old f s rest around below ℓ c x ns →
      ∃ x' ns', Goes mem P k x x' ∧ Running P G role render F g x₀ ns₀ κ₀ n₀ σ old f s rest around below ℓ e x' ns' := by
  induction hs with
  | zero => exact fun h => ⟨_, _, .here, h⟩
  | succ h hr ih =>
    intro x ns hx
    obtain ⟨d', ns', hd, hx'⟩ := running_next hF K hcheck hplain hf ho hσ hx h (alive_steps hr ha)
    obtain ⟨x', ns'', hg, hx''⟩ := ih ha hx'
    exact ⟨x', ns'', .next hd hg, hx''⟩

end

omit hF K hplain in
/-- What a block has made stays as it is when the block has ended, and the same is running as before. -/
theorem block_ends {x₀ : State (F := Tree.form M) mem} {ns₀ : List (Note mem (Tree.form M))} {κ₀ : Marks mem} {n₀ : Note mem (Tree.form M)} {σ : Site} {old : List Site} {s : Scope M.Ask}
    {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {ℓ : List (Ran M)} (ho : Opens P G role render F f x₀ ns₀ κ₀ σ old)
    (hσ : σ.region = s.id) {c : Conf (Tree.form M)} {v : Vars M} {w' : M.World} {o' : Past mem} {ns : List (Note mem (Tree.form M))}
    (h : Running P G role render F g x₀ ns₀ κ₀ n₀ σ old f s rest around below ℓ c (ends f s rest around v w' below, o') ns) :
    (∀ t, mem.New (x₀.1.world mem) w' t → Settled P G role render F (ends f s rest around v w' below, o') ns t) ∧ mem.rest w' = mem.rest (x₀.1.world mem) := by
  obtain ⟨κ, here, sites, n, p, hst, hw⟩ := h.stands
  have hst' := hst
  cases hst with
  | works hw _ hk =>
    exfalso
    have := congrArg List.length (show below = _ ++ _ :: _ from hw.conf)
    simp only [List.length_append, List.length_cons] at this
    have hk : _ = below.length := hk
    omega
  | @top _ _ _ ns htop hk =>
    have hlast : n.last (ends f s rest around v w' below, o') = w' := by simp only [Note.last, htop.now]; rfl
    rw [hlast] at hw
    refine ⟨fun t ht => ?_, hw.rest⟩
    obtain ⟨hown, hmark⟩ := hw.new ht
    have hsite : SiteIn here sites ([] ++ frames s rest around) := htop.seen.1.2.2
    have hhere : here = σ := within_site hσ hsite rfl hw.sites ho.old
    subst hhere
    have hlent := check_lent hcheck hf
    rcases hmark with hk | hk | hk
    · refine .inr ⟨κ, here, sites, n, f, _, _, _, hf, hst', hk, .inl fun hm => ?_, fun hl => (hlent _ hl).1 ho.known⟩
      cases sites with
      | nil => exact htop.seen.1.2.1.elim
      | cons τ sites =>
        obtain ⟨⟨_, _, _, _, hblock⟩, _, _⟩ := htop.seen.1.2.1
        have hm : here.region ∈ τ.region :: laterRegions sites (.stmts rest :: around) := hm
        rcases List.mem_cons.1 hm with hm | hm
        · rcases hw.sites τ (List.mem_cons_of_mem _ List.mem_cons_self) with h' | h'
          · rw [h'] at hblock
            have := ho.block
            rw [show here.block = false from hblock] at this; cases this
          · exact ho.old τ h' hm.symm
        · exact ho.out (hsite.2.2 _ hm)
    · exact .inr ⟨κ, here, sites, n, f, _, _, _, hf, hst', hk, .inr (.inr rfl), fun hl => (hlent _ hl).2 rfl⟩
    · exact .inl (htop.fixed hown hk)

/-- A block begins, and runs as far as its body does. -/
theorem block_runs {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {vars : Vars M} {w : M.World} {below : List (Layer (Tree.form M))} {o : Past mem}
    {ℓ : List (Ran M)} {ns₀ : List (Note mem (Tree.form M))} (h : Right P G role render F g ((begins f s body rest around vars w below, o), ℓ) ns₀) {k : Nat} {e : Conf (Tree.form M)}
    (hs : Steps P k (bodyStart f body vars w) e) (ha : Alive e) :
    ∃ κ₀ here₀ sites₀ n₀ σ, TopAt P G role render κ₀ here₀ sites₀ n₀ f (.inside (.stmts (.scope s body :: rest)) around vars) w (begins f s body rest around vars w below, o) ∧
      σ.region = s.id ∧ Opens P G role render F f (begins f s body rest around vars w below, o) ns₀ κ₀ σ (here₀ :: sites₀) ∧
      ∃ x' ns', Goes mem P (k + 1) (begins f s body rest around vars w below, o) x' ∧
        Running P G role render F g (begins f s body rest around vars w below, o) ns₀ κ₀ n₀ σ (here₀ :: sites₀) f s rest around below ℓ e x' ns' := by
  obtain ⟨κ₀, here₀, sites₀, n₀, p₀, hst⟩ := h.stands (.inl ⟨_, _, rfl, rfl⟩) hf
  have hst' := hst
  cases hst with
  | works hw _ hk =>
    exfalso
    have := congrArg List.length (show below = _ ++ _ :: _ from hw.conf)
    simp only [List.length_append, List.length_cons] at this
    have hk : _ = below.length := hk
    omega
  | @top _ _ _ ns htop hk =>
    have hstep : step P (begins f s body rest around vars w below) = .next ⟨.function f (.inside (.stmts body) (frames s rest around) vars) w, below⟩ := rfl
    have hafter : o.after P (begins f s body rest around vars w below) = o := rfl
    have hr := right_writes hF K hcheck hplain h (.inl hstep)
    have hleaves := right_leaves hF K hcheck h (.inl hstep)
    have ha' : After P (begins f s body rest around vars w below, o) (⟨.function f (.inside (.stmts body) (frames s rest around) vars) w, below⟩, o) := .more .here (.writes (.inl hstep) hleaves)
    obtain ⟨later, hout, htop', hreg, hlater⟩ := top_begins hF hcheck hf htop ha'
    have hfl : ((stmtsBlocks body).isEmpty = true ∧ stmtsFlat body = true) ∧ stmtsFlat rest = true := by
      have := htop.code.2.1
      simpa only [nowFlat, stmtsFlat, stmtFlat, Bool.and_eq_true] using this
    have hmem : (s, body) ∈ blocksAt (.inside (.stmts (.scope s body :: rest)) around vars) := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    have hfresh := htop.fresh _ hmem
    have hopens : Opens P G role render F f (begins f s body rest around vars w below, o) (n₀ :: ns) κ₀ { region := s.id, block := true, open_ := later } (here₀ :: sites₀) := by
      refine ⟨rfl, List.mem_map.2 ⟨_, htop.code.1.subset hmem, rfl⟩, hout, hfresh.2, fun {t i} hi hw hl => .inr ⟨κ₀, here₀, sites₀, n₀, f, _, _, i, hf, hst', hi, ?_, hl⟩⟩
      rcases hw with hw | hw | hw | hw
      · exact absurd (hi.trans (congrArg some hw)) (hfresh.1 t)
      · exact .inr (.inl hw)
      · exact .inr (.inr hw)
      · exact .inl fun hm => (hlater i hm).elim (fun h => absurd (hi.trans (congrArg some h)) (hfresh.1 t)) hw
    have hrun : Running P G role render F g (begins f s body rest around vars w below, o) (n₀ :: ns) κ₀ n₀ { region := s.id, block := true, open_ := later } (here₀ :: sites₀) f s rest around
        below ℓ (bodyStart f body vars w) (⟨.function f (.inside (.stmts body) (frames s rest around) vars) w, below⟩, o) (n₀ :: ns) := by
      refine ⟨hr, ha', fun ht => ⟨settled_next hF K hcheck h.told h.layered h.whole ht (.inl hstep) hleaves, settled_writes hF K hcheck h.told h.whole ht (.inl hstep)⟩, .self (around := []) (.body hfl.1.2 (List.isEmpty_iff.1 hfl.1.1) vars), κ₀, _, _, n₀, _, .top htop' rfl, fun _ => .inl rfl, fun _ h => h, rfl, fun τ hτ => ?_, fun {t} ht => ?_, fun {t} ht => ?_, ?_⟩
      · rcases List.mem_cons.1 hτ with rfl | hτ
        · exact .inl rfl
        · rcases List.mem_cons.1 hτ with rfl | hτ
          · exact .inr List.mem_cons_self
          · exact .inr hτ
      · simp only [Note.last, htop.now] at ht; exact absurd ht.2 ht.1
      · simp only [Note.last, htop.now]; exact ht
      · simp only [Note.last, htop.now]; rfl
    obtain ⟨x', ns', hg, hx⟩ := running_goes hF K hcheck hplain hf hopens rfl hs ha hrun
    exact ⟨κ₀, here₀, sites₀, n₀, _, htop, rfl, hopens, x', ns', .next hstep hg, hx⟩

end

end ReactCompiler.Blocks
