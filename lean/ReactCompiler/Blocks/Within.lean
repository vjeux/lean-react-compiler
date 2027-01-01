import ReactCompiler.Blocks.Sound

/-!
# While a block runs

`Within` compares a render in one of its blocks with what it was when the block began: no object that was there got a new mark, and all that is new is the block's or was given away.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

section
variable (P) (G : M.Fn → Guide) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Prop) (F : Footing mem)

/-- In the render `f` a block of the site `σ` began at `x₀`, when the objects had the marks `κ₀`. What is given away or looked at in it is over by then. -/
structure Opens (f : M.Fn) (x₀ : State (F := Tree.form M) mem) (ns₀ : List (Note mem (Tree.form M))) (κ₀ : Marks mem) (σ : Site) (old : List Site) : Prop where
  block : σ.block = true
  /-- The sites that the render had before. -/
  old : ∀ τ ∈ old, τ.region ≠ σ.region
  over : ∀ {t i}, κ₀ t = some i → i = σ.region ∨ i = 0 ∨ i = 1 ∨ i ∉ σ.open_ → i ∉ (G f).lent → Settled P G role render F x₀ ns₀ t

/-- While that block runs: the marks, the note and the sites of the render, beside those of the beginning. `w₁` is the world when the running instruction of the render began, or that of now. -/
structure Within (x₀ : State (F := Tree.form M) mem) (ns₀ : List (Note mem (Tree.form M))) (κ₀ : Marks mem) (n₀ : Note mem (Tree.form M)) (σ : Site) (old : List Site)
    (κ : Marks mem) (n : Note mem (Tree.form M)) (here : Site) (sites : List Site) (w₁ : M.World) : Prop where
  marks : ∀ {t}, mem.Has (x₀.1.world mem) t → κ t = κ₀ t ∨ κ t = none ∧ Settled P G role render F x₀ ns₀ t
  own : ∀ {t}, mem.Has (x₀.1.world mem) t → n.own t → n₀.own t
  since : n.since = n₀.since
  sites : ∀ τ ∈ here :: sites, τ = σ ∨ τ ∈ old ∨ τ.block = false
  new : ∀ {t}, mem.New (x₀.1.world mem) w₁ t → n.own t ∧ (κ t = some σ.region ∨ κ t = some 1 ∨ κ t = none)
  has : ∀ {t}, mem.Has (x₀.1.world mem) t → mem.Has w₁ t
  rest : mem.rest w₁ = mem.rest (x₀.1.world mem)

end

/-- In a block an instruction calls no hook, and what it gets to is of the block or of regions that were over before it. -/
theorem block_action {G : Guide} {role : Action M.Op → Role} {here : Site} {blocks : List Nat} {op : M.Op} {args targets : List Place} {k : Kind} (hb : here.block = true)
    (h : actionOK G role here blocks (.op op args k targets) = true) :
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
    (h : SiteIn here sites (pre ++ frames s rest around)) (hf : openBlocks pre = []) (hs : ∀ τ ∈ here :: sites, τ = σ ∨ τ ∈ old ∨ τ.block = false)
    (ho : ∀ τ ∈ old, τ.region ≠ σ.region) : here = σ := by
  have hb : openBlocks (pre ++ frames s rest around) = s :: openBlocks around := by
    have : openBlocks (pre ++ frames s rest around) = openBlocks pre ++ openBlocks (frames s rest around) := List.filterMap_append
    rw [this, hf]; rfl
  unfold SiteIn at h
  rw [hb] at h
  rcases hs here List.mem_cons_self with h' | h' | h'
  · exact h'
  · exact absurd (h.2.1.trans hr.symm) (ho _ h')
  · rw [h.1] at h'; cases h'

theorem done_now {role : M.Fn → At M → Role} {n : Note mem (Tree.form M)} {x : State (F := Tree.form M) mem} {p : At M} {vs : List M.Value} {y : State (F := Tree.form M) mem}
    (hn : n.now = some (p, vs, y)) (hr : (role n.fn p).isHook = false) : n.done role x = { n with now := none, own := with_ mem n.own (y.1.world mem) (x.1.world mem) } := by
  unfold Note.done
  rw [hn]
  simp only
  cases h : role n.fn p <;> first
    | rfl
    | (rw [h] at hr; cases hr)

section
variable {G : M.Fn → Guide} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Prop} {f : M.Fn}

/-- A step in the block. -/
theorem within_step (hG : ∀ b ∈ regionIds (P f), b ∈ (G f).holds 1) {x₀ : State (F := Tree.form M) mem} {ns₀ : List (Note mem (Tree.form M))} {κ₀ : Marks mem}
    {n₀ : Note mem (Tree.form M)} {σ : Site} {old : List Site} (ho : Opens P G role render F f x₀ ns₀ κ₀ σ old) {s : Scope M.Ask} (hσ : σ.region = s.id)
    {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {κ κ' : Marks mem} {n n' : Note mem (Tree.form M)} {here here' : Site} {sites sites' : List Site}
    {x x' : State (F := Tree.form M) mem} (h : Within P G role render F x₀ ns₀ κ₀ n₀ σ old κ n here sites (n.last x))
    {now : Tree.Now M} {pre : List (Frame M.Op M.Ask)} {v : Vars M} (hfree : FreeAt (.inside now pre v))
    (ht : Turned P G role render κ here sites n f (.inside now (pre ++ frames s rest around) v) x x' κ' n')
    (hn : Near (.inside now (pre ++ frames s rest around) v) here sites here' sites') : Within P G role render F x₀ ns₀ κ₀ n₀ σ old κ' n' here' sites' (n'.last x') := by
  have hsites : ∀ τ ∈ here' :: sites', τ = σ ∨ τ ∈ old ∨ τ.block = false := fun τ hτ => by
    rcases hn (fun s' body rest' around' v' e => by
      cases e
      have := hfree.1
      cases this) τ hτ with h' | h'
    · exact h.sites τ h'
    · exact .inr (.inr h')
  cases ht with
  | same hl => rw [hl]; exact ⟨h.marks, h.own, h.since, hsites, h.new, h.has, h.rest⟩
  | @ended vs op y w₀ w' top hr hnow hy hw hhas hrest =>
    have hhere : here = σ := within_site hσ top.seen.1.2.2 hfree.2.1 h.sites ho.old
    subst hhere
    have hlast : n.last x = w₀ := by simp only [Note.last, hnow]; exact hy
    rw [hlast] at h
    obtain ⟨args, k, targets, around', v', hp, hread⟩ := runs_place hr
    cases hp
    obtain ⟨hhook, hreach⟩ := block_action ho.block (show actionOK (G f) (role f) here (blockIds (P f)) (.op op args k targets) = true from top.seen.1.1.1)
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

end ReactCompiler.Blocks
