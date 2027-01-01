import ReactCompiler.Blocks.Both

/-!
# A block that runs to its end

What holds of a whole run of a block: with anything around it, it goes the same way (`steps_plugged`), it writes only its own variables (`steps_writes`), and no object is known in it
that isn't there (`steps_whole`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {near : M.World → M.World → Prop}

/-! ## Some steps -/

theorem steps_one {n : Nat} {c d d' : Conf (Tree.form M)} (h : Steps P n c d) (h' : Steps P n c d') : d = d' := by
  induction h with
  | zero => cases h'; rfl
  | succ hs _ ih => cases h' with
    | succ hs' hr => rw [hs] at hs'; cases hs'; exact ih hr

theorem steps_split {n k : Nat} (hk : k ≤ n) {c d : Conf (Tree.form M)} (h : Steps P n c d) : ∃ e, Steps P k c e ∧ Steps P (n - k) e d := by
  induction h generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨_, .zero, .zero⟩
  | @succ n c c' d hs hr ih =>
    cases k with
    | zero => exact ⟨c, .zero, .succ hs hr⟩
    | succ k =>
      obtain ⟨e, h₁, h₂⟩ := ih (k := k) (by omega)
      exact ⟨e, .succ hs h₁, by rwa [Nat.succ_sub_succ]⟩

section
variable {t : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {f : M.Fn}

/-- A block that runs to its end does so with anything around it. -/
theorem steps_plugged {n : Nat} {c e d : Conf (Tree.form M)} (h : Steps P n c e) {m : Nat} {v : Vars M} {w : M.World} (he : Steps P m e (bodyEnd f v w)) (hp : Plugged t below f c d) :
    ∃ d', Steps P n d d' ∧ Plugged t below f e d' := by
  induction h generalizing d with
  | zero => exact ⟨d, .zero, hp⟩
  | @succ n c c' e hs hr ih =>
    have : ∃ k, Steps P k c' (bodyEnd f v w) := by
      clear ih hp hs
      induction hr with
      | zero => exact ⟨m, he⟩
      | succ h _ ih => obtain ⟨k, hk⟩ := ih he; exact ⟨k + 1, .succ h hk⟩
    obtain ⟨k, hk⟩ := this
    obtain ⟨d₁, h₁, hp₁⟩ := step_plugged hp hs hk
    obtain ⟨d', h₂, hp'⟩ := ih he hp₁
    exact ⟨d', .succ h₁ h₂, hp'⟩

/-- The same as a run of the source, with what it remembers: the calls that are running are the same at the end. -/
theorem goes_plugged {n : Nat} {c e d : Conf (Tree.form M)} (h : Steps P n c e) {m : Nat} {v : Vars M} {w : M.World} (he : Steps P m e (bodyEnd f v w)) (hp : Plugged t below f c d)
    {o o₀ : Past mem} (hi : ∃ extra, o.calls = extra ++ o₀.calls ∧ extra.length + 1 = (fns c).length) :
    ∃ d' o', Goes mem P (d, o) (d', o') ∧ Plugged t below f e d' ∧ (∃ extra, o'.calls = extra ++ o₀.calls ∧ extra.length + 1 = (fns e).length) := by
  induction h generalizing d o with
  | zero => exact ⟨d, o, .here, hp, hi⟩
  | @succ n c c' e hs hr ih =>
    have : ∃ k, Steps P k c' (bodyEnd f v w) := by
      clear ih hp hs hi
      induction hr with
      | zero => exact ⟨m, he⟩
      | succ h _ ih => obtain ⟨k, hk⟩ := ih he; exact ⟨k + 1, .succ h hk⟩
    obtain ⟨k, hk⟩ := this
    obtain ⟨d₁, h₁, hp₁⟩ := step_plugged hp hs hk
    obtain ⟨d', o', h₂, hp', hi'⟩ := ih he hp₁ (inner_step hp hs h₁ hi)
    exact ⟨d', o', .next h₁ h₂, hp', hi'⟩

end

/-- What is remembered only gets more. -/
theorem past_after {c : Conf (Tree.form M)} {o : Past mem} : (o.after P c).kept = o.kept ∧ ∀ f t, o.made f t → (o.after P c).made f t := by
  refine ⟨Past.kept_after P o c, fun f t h => ?_⟩
  unfold Past.after
  split <;> split <;> first
    | exact h
    | exact .inl h

theorem goes_past {x y : Conf (Tree.form M) × Past mem} (h : Goes mem P x y) : y.2.kept = x.2.kept ∧ ∀ f t, x.2.made f t → y.2.made f t := by
  induction h with
  | here => exact ⟨rfl, fun _ _ h => h⟩
  | next _ _ ih => exact ⟨ih.1.trans past_after.1, fun f t h => ih.2 f t (past_after.2 f t h)⟩

theorem goes_later {x y : Conf (Tree.form M) × Past mem} (h : Goes mem P x y) (ℓ : List (Ran M)) : Later P (x, ℓ) (y, ℓ) := by
  induction h with
  | here => exact .here
  | next h _ ih => exact (Later.more .here (.step h)).trans P ih

/-- Some steps of the source are steps with reuse, when what stands for something else isn't changed. -/
theorem goes_star {x y : Conf (Tree.form M) × Past mem} (h : Goes mem P x y) (hk : ∀ z, Goes mem P x z → ∀ t, x.2.kept t → mem.cell (z.1.world mem) t = mem.cell (x.1.world mem) t) :
    (reusing mem P).Star x y := by
  induction h with
  | here => exact .here
  | @next c o c' y h hr ih =>
    have h₁ : Goes mem P (c, o) (c', o.after P c) := .next h .here
    refine .next (R := reusing mem P) (t := (c', o.after P c)) ⟨(c, o), .nothing, h, fun t ht => hk _ h₁ t ht, rfl⟩ (ih fun z hz t ht => ?_)
    have ht : o.kept t := by have := (past_after (P := P) (c := c) (o := o)).1; exact this ▸ ht
    exact (hk z (.next h hz) t ht).trans (hk _ h₁ t ht).symm

/-! ## The variables of the function -/

inductive BottomLayers (S : At M → Prop) : List (Layer (Tree.form M)) → Prop where
  | bottom {f p} (h : S p) : BottomLayers S [.function f p]
  | more {l ls} (h : BottomLayers S ls) : BottomLayers S (l :: ls)

/-- What holds of the place of the function in whose block this runs. -/
inductive BottomAt (S : At M → Prop) : Conf (Tree.form M) → Prop where
  | self {f p w} (h : S p) : BottomAt S ⟨.function f p w, []⟩
  | above {now ls} (h : BottomLayers S ls) : BottomAt S ⟨now, ls⟩

theorem bottom_step {S : At M → Prop} (hturn : ∀ p p', S p → turn p = .goes p' → S p') (hafter : ∀ p e, S p → S (after p e)) {c c' : Conf (Tree.form M)} (h : BottomAt S c)
    (hs : step P c = .next c') : BottomAt S c' := by
  have back {ls} (h : BottomLayers S ls) {e w} (hs : goesBack P e w ls = .next c') : BottomAt S c' := by
    cases h with
    | bottom h => cases hs; exact .self (hafter _ e h)
    | @more l _ h => cases l <;> cases hs <;> exact .above h
  cases h with
  | @self f p w h =>
    cases hx : turn p with
    | goes => rw [step_goes hx] at hs; cases hs; exact .self (hturn _ _ h hx)
    | runs => rw [step_runs hx] at hs; cases hs; exact .above (.bottom h)
    | ends => rw [step_ends hx] at hs; cases hs
    | stops => rw [step_stops hx] at hs; cases hs
  | @above now ls h =>
    cases now with
    | function g p w =>
      cases hx : turn p with
      | goes => rw [step_goes hx] at hs; cases hs; exact .above h
      | runs => rw [step_runs hx] at hs; cases hs; exact .above (.more h)
      | ends => rw [step_ends hx] at hs; exact back h hs
      | stops => rw [step_stops hx] at hs; cases hs
    | instr g =>
      simp only [step] at hs
      cases hx : M.step g with
      | next => rw [hx] at hs; cases hs; exact .above h
      | needs => rw [hx] at hs; cases hs
      | calls => rw [hx] at hs; cases hs; exact .above (.more h)
      | ends => rw [hx] at hs; exact back h hs
      | stops => rw [hx] at hs; cases hs

theorem steps_bottom {S : At M → Prop} (hturn : ∀ p p', S p → turn p = .goes p' → S p') (hafter : ∀ p e, S p → S (after p e)) {n : Nat} {c c' : Conf (Tree.form M)}
    (h : Steps P n c c') (hb : BottomAt S c) : BottomAt S c' := by
  induction h with
  | zero => exact hb
  | succ hs _ ih => exact ih (bottom_step hturn hafter hb hs)

/-- A block writes no variable that isn't written in its body. -/
theorem steps_writes {n : Nat} {f : M.Fn} {body : List (Stmt M.Op M.Ask)} {v v' : Vars M} {w w' : M.World} (hb : stmtsFlat body = true) (hnil : stmtsBlocks body = [])
    (h : Steps P n (bodyStart f body v w) (bodyEnd f v' w')) {y : Nat} (hy : y ∉ stmtsWrites body) : v' y = v y := by
  let S : At M → Prop := fun p => match p with
    | .inside now around u => (nowFlat now = true ∧ framesFlat around = true) ∧ codeBlocks now around = [] ∧ (∀ x ∈ codeWrites now around, x ∈ stmtsWrites body) ∧
        ∀ x, x ∉ stmtsWrites body → u x = v x
    | _ => True
  have less {now around u p W os} (hp : S (.inside now around u)) (hl : Less (codeBlocks now around) os W u p) (hw : W = codeWrites now around) : S p := by
    subst hw
    cases p with
    | inside =>
      refine ⟨hl.2.1, List.sublist_nil.1 (by have := hl.1; rwa [hp.2.1] at this), fun x hx => hp.2.2.1 x (hl.2.2.2.1 x hx), fun x hx => ?_⟩
      exact (hl.2.2.2.2 x fun h => hx (hp.2.2.1 x h)).trans (hp.2.2.2 x hx)
    | _ => trivial
  have := steps_bottom (S := S) (fun p p' hp ht => ?_) (fun p e hp => ?_) h (.self ?_)
  · cases this with
    | self h => exact h.2.2.2 y hy
    | above h => cases h
  · cases p with
    | inside now around u =>
      rcases turn_less hp.1.1 hp.1.2 ht with ⟨s, b, rest, rfl, _⟩ | hl
      · have := hp.2.1; cases this
      · exact less hp hl rfl
    | ends | stops => cases ht
  · cases p with
    | inside now around u => exact less hp (after_less hp.1.2 e) rfl
    | ends | stops => cases e <;> trivial
  · refine ⟨⟨hb, rfl⟩, ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · show stmtsBlocks body ++ [] = []; rw [hnil]; rfl
    · simpa only [codeWrites, nowWrites, framesWrites, List.append_nil] using hx

/-! ## No object that isn't there -/

/-- Nothing in it has an object that isn't there: it is like itself, when only what is equal is alike. -/
abbrev WholeConf (F : Footing mem) (c : Conf (Tree.form M)) : Prop := ConfBoth (.equal M) F () c c

theorem steps_whole (hF : F.Lawful) {n : Nat} {c c' : Conf (Tree.form M)} (h : Steps P n c c') (hc : WholeConf F c) : WholeConf F c' := by
  induction h with
  | zero => exact hc
  | succ hs _ ih =>
    refine ih ?_
    have := step_both (Likeness.equal_lawful M) hF (P := P) hc
    rw [hs] at this
    cases this with
    | next hs' _ hc' => rw [hs] at hs'; cases hs'; exact hc'
    | stops hs' => rw [hs] at hs'; cases hs'

end ReactCompiler.Blocks
