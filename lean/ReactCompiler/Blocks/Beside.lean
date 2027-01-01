import ReactCompiler.Blocks.Inside

/-!
# Beside a run that remembers

`Beside` says how a run of the source, with reuse, stands beside a run that remembers. Each step that both make keeps it (`beside_step`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {near : M.World → M.World → Prop} {g₀ : M.Going}

/-! ## Objects stay there -/

section
variable (hF : F.Lawful)
include hF

theorem gets_has {c c' : Conf (Tree.form M)} {g : M.Going} {k : M.Choice → Option (Conf (Tree.form M))} {x : M.Choice} (h : step P c = .needs g k) (hx : k x = some c') {t : mem.Ref}
    (ht : mem.Has (c.world mem) t) : mem.Has (c'.world mem) t := by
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
    | needs k' =>
      rw [hg] at h; cases h
      obtain ⟨g'', hx', rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hF.needs_has hg hx' ht

theorem goes_has {n : Nat} {x y : Conf (Tree.form M) × Past mem} (h : Goes mem P n x y) {t : mem.Ref} (ht : mem.Has (x.1.world mem) t) : mem.Has (y.1.world mem) t := by
  induction h with
  | here => exact ht
  | next h _ ih => exact ih (step_has hF h ht)

theorem later_has {x y : Track mem} (h : Later P x y) {t : mem.Ref} (ht : mem.Has x.world t) : mem.Has y.world t := by
  induction h with
  | here => exact ht
  | more _ hm ih =>
    cases hm with
    | step h => exact step_has hF h ih
    | gets h hx => exact gets_has hF h hx ih
    | block _ _ ho => exact goes_has hF ho ih
    | replaced _ _ ho => exact goes_has hF ho ih

end

/-! ## The runs of blocks so far -/

/-- The objects of a world that are as they were, and stay so. -/
def Known (P : Program (Tree.form M)) (x : Track mem) (w : M.World) (t : mem.Ref) : Prop := mem.Has w t ∧ mem.cell x.world t = mem.cell w t ∧ Steady P x t

theorem Known.later {x y : Track mem} {w : M.World} {t : mem.Ref} (h : Known P x w t) (hl : Later P x y) : Known P y w t := ⟨h.1, (h.2.2 y hl).trans h.2.1, h.2.2.later P hl⟩

/-- What is known of a block that has run: it can be run again in the same way. -/
structure RunOK (P : Program (Tree.form M)) (F : Footing mem) (x : Track mem) (r : Ran M) : Prop where
  code : (r.scope, r.body) ∈ stmtsBlocks (P r.f).body
  runs : ∃ n, Steps P n (bodyStart r.f r.body r.vars r.world) (bodyEnd r.f r.vars' r.world')
  sees : ∀ {k c g'}, Steps P k (bodyStart r.f r.body r.vars r.world) c → c.now = .instr g' → F.sees (with_ mem (Known P x r.world) r.world (c.world mem)) g'
  whole : mem.Whole r.world
  only : ∀ y ∈ blockReads r.scope r.body, ∀ v, r.vars y = some v → Only mem.onValue (mem.Has r.world) v
  /-- What it has made is as it was at its end, and stays so. -/
  new : ∀ t, r.New mem t → mem.cell x.world t = mem.cell r.world' t ∧ Steady P x t
  has : ∀ t, mem.Has r.world' t → mem.Has x.world t
  deps : ∀ d ∈ r.scope.dependencies, d.path = [] ∧ d.place.decl ∉ stmtsWrites r.body

theorem RunOK.later (hF : F.Lawful) {x y : Track mem} {r : Ran M} (h : RunOK P F x r) (hl : Later P x y) : RunOK P F y r where
  code := h.code
  runs := h.runs
  sees hc hg := hF.sees_more (fun _ ht => ht.imp_left (·.later hl)) (h.sees hc hg)
  whole := h.whole
  only := h.only
  new t ht := ⟨((h.new t ht).2 y hl).trans (h.new t ht).1, (h.new t ht).2.later P hl⟩
  has t ht := later_has hF hl (h.has t ht)
  deps := h.deps

/-- The state that a run of the source begins in. -/
abbrev first (mem : Memory M) (g : M.Going) : Track mem := ((⟨.instr g, []⟩, .none mem), [])

/-- What holds of the two runs at any time. -/
structure Common (L : Likeness M) (F : Footing mem) (P : Program (Tree.form M)) (near : M.World → M.World → Prop) (g₀ : M.Going) (x : Track mem) (m : L.Match)
    (b : Conf (Tree.form M) × Caches M) : Prop where
  reach : Later P (first mem g₀) x
  runs : ∀ r ∈ x.2, RunOK P F x r
  /-- One block runs after the other. -/
  order : x.2.Pairwise fun r r' => ∀ t, mem.Has r.world' t → mem.Has r'.world t
  conf : ConfBoth L F m x.1.1 b.1
  calls : CallsOK L mem P near x.2 x.1.2.made x.world m (fns x.1.1) x.1.2.calls b.2.now
  left : LeftOK L mem near x.2 x.1.2.made m b.2.left
  kept : ∀ t, x.1.2.kept t → ∃ r ∈ x.2, r.New mem t

/-- The run of the source is in a block. -/
inductive InBlock (F : Footing mem) (P : Program (Tree.form M)) (g₀ : M.Going) : Track mem → Prop where
  | mk {f s body rest around vars w below o₀ ℓ c cs k cb d o} (reach : Later P (first mem g₀) ((begins f s body rest around vars w below, o₀), ℓ)) (hc : o₀.calls = c :: cs)
      (runs : ∀ r ∈ ℓ, RunOK P F ((begins f s body rest around vars w below, o₀), ℓ) r)
      (steps : Steps P k (bodyStart f body vars w) cb) (goes : Goes mem P (k + 1) (begins f s body rest around vars w below, o₀) (d, o))
      (plugged : Plugged (frames s rest around) below f cb d) (free : Free cb)
      (code : ((s, body) :: (stmtsBlocks rest ++ framesBlocks around)).Sublist (stmtsBlocks (P f).body)) (flat : stmtsFlat rest = true ∧ framesFlat around = true)
      (outside : openBlocks around = []) (below_ : ∀ fp ∈ layerFns below, openAt fp.2 = [] ∧ Code P fp.1 fp.2) (whole : mem.Whole w)
      (only : ∀ y ∈ blockReads s body, ∀ v, vars y = some v → Only mem.onValue (mem.Has w) v) (has : ∀ t, mem.Has c.began t → mem.Has w t)
      (older : ∀ r ∈ ℓ, ∀ t, mem.Has r.world' t → mem.Has w t) (inner : ∃ extra, o.calls = extra ++ o₀.calls ∧ extra.length + 1 = (fns cb).length) : InBlock F P g₀ ((d, o), ℓ)

/-- How the two runs stand beside each other. -/
structure Beside (L : Likeness M) (F : Footing mem) (P : Program (Tree.form M)) (near : M.World → M.World → Prop) (g₀ : M.Going) (x : Track mem) (m : L.Match)
    (b : Conf (Tree.form M) × Caches M) : Prop where
  common : Common L F P near g₀ x m b
  where_ : Outside x.1.1 ∨ InBlock F P g₀ x

/-! ## Steps in a block -/

theorem Goes.snoc {n : Nat} {x : Conf (Tree.form M) × Past mem} {c c' : Conf (Tree.form M)} {o : Past mem} (h : Goes mem P n x (c, o)) (hs : step P c = .next c') :
    Goes mem P (n + 1) x (c', o.after P c) := by
  generalize hy : (c, o) = y at h
  induction h with
  | here => cases hy; exact .next hs .here
  | next h _ ih => exact .next h (ih hy)

/-- The calls that begin and end in a block are those of other functions. -/
theorem inner_step {t : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {f : M.Fn} {c d c' d' : Conf (Tree.form M)} (h : Plugged t below f c d)
    (hc : step P c = .next c') (hd : step P d = .next d') {o o₀ : Past mem} (hi : ∃ extra, o.calls = extra ++ o₀.calls ∧ extra.length + 1 = (fns c).length) :
    ∃ extra, (o.after P d).calls = extra ++ o₀.calls ∧ extra.length + 1 = (fns c').length := by
  have back {e w ls} (h : goesBack P e w ls = .next c') : (fns c').length = (layerFns ls).length := by
    rcases goesBack_fns h with h | ⟨f, p, rest, h, h'⟩
    · rw [h]
    · rw [h, h']; rfl
  have layers {ls ls'} (h : PluggedLayers t below f ls ls') : 1 ≤ (layerFns ls).length := by
    induction h with
    | bottom => exact Nat.le_refl _
    | @more l _ _ _ ih => cases l with
      | function => exact Nat.le_succ_of_le ih
      | instr => exact ih
  cases h with
  | @self now around v w hf =>
    cases hx : turn (.inside now around v) with
    | goes p =>
      rw [step_goes hx] at hc; cases hc
      have ho := turn_out t (now := now) (around := around) (v := v) hf.2.1
      rw [hx] at ho
      generalize hy : turn (.inside now (around ++ t) v) = y at ho
      cases ho with
      | goes =>
        have : (o.after P ⟨.function f (.inside now (around ++ t) v) w, below⟩) = o := by
          simp only [Past.after, show (Tree.form M).turn (P f) (.inside now (around ++ t) v) = _ from hy]
        rw [this]; exact hi
    | runs =>
      rw [step_runs hx] at hc; cases hc
      have : (o.after P ⟨.function f (.inside now (around ++ t) v) w, below⟩) = o := by
        simp only [Past.after, show (Tree.form M).turn (P f) (.inside now (around ++ t) v) = _ from runs_under hf.2.1 hx]
      rw [this]; exact hi
    | ends => rw [step_ends hx] at hc; cases hc
    | stops => rw [step_stops hx] at hc; cases hc
  | @above now ls ls' h =>
    obtain ⟨extra, he, hn⟩ := hi
    cases now with
    | function g p w =>
      have turned : (Tree.form M).turn (P g) p = turn p := rfl
      cases hx : turn p with
      | goes =>
        rw [step_goes hx] at hc; cases hc
        have : (o.after P ⟨.function g p w, ls'⟩) = o := by simp only [Past.after, turned, hx]
        rw [this]; exact ⟨extra, he, hn⟩
      | runs =>
        rw [step_runs hx] at hc; cases hc
        have : (o.after P ⟨.function g p w, ls'⟩) = o := by simp only [Past.after, turned, hx]
        rw [this]; exact ⟨extra, he, hn⟩
      | ends =>
        rw [step_ends hx] at hc
        have hl := layers h
        simp only [fns, List.length_cons] at hn
        cases extra with
        | nil => simp only [List.length_nil] at hn; omega
        | cons c₁ extra =>
          refine ⟨extra, ?_, by rw [back hc]; simpa using hn⟩
          simp only [Past.after, turned, hx, he, List.cons_append]
      | stops => rw [step_stops hx] at hc; cases hc
    | instr g =>
      simp only [step] at hc
      cases hx : M.step g with
      | next =>
        rw [hx] at hc; cases hc
        have : (o.after P ⟨.instr g, ls'⟩) = o := by simp only [Past.after, hx]
        rw [this]; exact ⟨extra, he, hn⟩
      | needs => rw [hx] at hc; cases hc
      | calls f' vs u =>
        rw [hx] at hc; cases hc
        refine ⟨⟨u, fun _ => False⟩ :: extra, ?_, ?_⟩
        · simp only [Past.after, hx, he, List.cons_append]
        · simp only [fns, layerFns, List.length_cons] at hn ⊢; omega
      | ends =>
        rw [hx] at hc
        have : (o.after P ⟨.instr g, ls'⟩) = o := by simp only [Past.after, hx]
        rw [this]
        exact ⟨extra, he, by rw [back hc]; exact hn⟩
      | stops => rw [hx] at hc; cases hc

/-- A step of the source in a block: it's still in the block, or outside of all blocks. -/
theorem inBlock_step (hP : Setup L mem P near) (hfine : Fine P F near g₀) {d d' : Conf (Tree.form M)} {o : Past mem} {ℓ : List (Ran M)} (h : InBlock F P g₀ ((d, o), ℓ))
    (hd : step P d = .next d') : InBlock F P g₀ ((d', o.after P d), ℓ) ∨ Outside d' := by
  cases h with
  | @mk f s body rest around vars w below o₀ _ c cs k cb _ _ reach hc runs steps goes plugged free code flat outside below_ whole only has older inner =>
    rcases plugged_step plugged hd with ⟨cb', hcb, hp⟩ | hleft
    · refine .inl (.mk reach hc runs (steps_snoc.2 ⟨cb, steps, hcb⟩) (goes.snoc hd) hp (free_step hP.flat free hcb fun g f' vs u hg hs => ?_) code flat outside below_ whole only has older
        (inner_step plugged hcb hd inner))
      exact hfine.calls reach steps hg hs
    · exact .inr (left_outside flat outside below_ hleft)

/-! ## Steps that both runs make -/

theorem CallsOK.code {ℓ : List (Ran M)} {made : M.Fn → mem.Ref → Prop} {w : M.World} {m : L.Match} {fps : List (M.Fn × At M)} {cs : List (Call mem)}
    {κs : List (M.World × Cache M)} (h : CallsOK L mem P near ℓ made w m fps cs κs) : ∀ fp ∈ fps, Code P fp.1 fp.2 := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons h _ ih =>
    intro fp hfp
    rcases List.mem_cons.1 hfp with rfl | hfp
    · exact h.code
    · exact ih fp hfp

/-- The place of the function on top, in a block: nothing in it begins a block, and it is at the end of one only when the body of the block is done. -/
theorem InBlock.top {f : M.Fn} {p : At M} {u : M.World} {b : List (Layer (Tree.form M))} {o : Past mem} {ℓ : List (Ran M)} (h : InBlock F P g₀ ((⟨.function f p u, b⟩, o), ℓ)) :
    (∀ s body rest around v, p ≠ .inside (.stmts (.scope s body :: rest)) around v) ∧
      ∀ s v, leaves p = some (s, v) → ∃ body rest around vars w o₀ c cs k, p = .inside (.stmts []) (frames s rest around) v ∧
        Later P (first mem g₀) ((begins f s body rest around vars w b, o₀), ℓ) ∧ o₀.calls = c :: cs ∧ (∀ r ∈ ℓ, RunOK P F ((begins f s body rest around vars w b, o₀), ℓ) r) ∧
        Steps P k (bodyStart f body vars w) (bodyEnd f v u) ∧ Goes mem P (k + 1) (begins f s body rest around vars w b, o₀) (ends f s rest around v u b, o) ∧
        ((s, body) :: (stmtsBlocks rest ++ framesBlocks around)).Sublist (stmtsBlocks (P f).body) ∧ (stmtsFlat rest = true ∧ framesFlat around = true) ∧
        openBlocks around = [] ∧ (∀ fp ∈ layerFns b, openAt fp.2 = [] ∧ Code P fp.1 fp.2) ∧ mem.Whole w ∧
        (∀ y ∈ blockReads s body, ∀ v, vars y = some v → Only mem.onValue (mem.Has w) v) ∧ (∀ t, mem.Has c.began t → mem.Has w t) ∧
        (∀ r ∈ ℓ, ∀ t, mem.Has r.world' t → mem.Has w t) ∧ o.calls = c :: cs := by
  cases h with
  | @mk f₀ s₀ body rest around vars w below o₀ _ c cs k cb _ _ reach hc runs steps goes plugged free code flat outside below_ whole only has older inner =>
    cases plugged with
    | @self now around' v' =>
      have hfree := free _ List.mem_cons_self
      constructor
      · rintro s body' rest' around'' v e
        cases e
        have := hfree.1
        cases this
      · rintro s v hl
        cases now with
        | value | given => cases hl
        | stmts ss =>
          cases ss with
          | cons => cases hl
          | nil =>
            cases around' with
            | cons fr around' =>
              cases fr <;> first
                | (cases hl; done)
                | (have := hfree.2.1; cases this)
            | nil =>
              cases hl
              obtain ⟨extra, he, hn⟩ := inner
              have : extra = [] := List.length_eq_zero_iff.1 (by simpa [fns, layerFns] using hn)
              subst this
              exact ⟨body, rest, around, vars, w, o₀, c, cs, k, rfl, reach, hc, runs, steps, goes, code, flat, outside, below_, whole, only, has, older, he.trans hc⟩
    | above hls =>
      have hfree := free (f, p) List.mem_cons_self
      constructor
      · rintro s body' rest' around'' v rfl
        have := hfree.1
        cases this
      · rintro s v hl
        cases p with
        | ends | stops => cases hl
        | inside now around' v' =>
          cases now with
          | value | given => cases hl
          | stmts ss => cases ss with
            | cons => cases hl
            | nil => cases around' with
              | nil => cases hl
              | cons fr around' =>
                cases fr <;> first
                  | (cases hl; done)
                  | (have := hfree.2.1; cases this)

end ReactCompiler.Blocks
