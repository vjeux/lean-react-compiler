import ReactCompiler.Blocks.Invariant

/-!
# In a block

While a block runs, its body goes like a function of its own, and what is around it waits (`Plugged`). Then it comes to its end, or is left in another way: something is thrown, the
function returns, or it goes to another place.
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

inductive PluggedLayers (t : List (Frame M.Op M.Ask)) (below : List (Layer (Tree.form M))) (f : M.Fn) : List (Layer (Tree.form M)) → List (Layer (Tree.form M)) → Prop where
  | bottom {now around v} : PluggedLayers t below f [.function f (.inside now around v)] (.function f (.inside now (around ++ t) v) :: below)
  | more {l ls ls'} (h : PluggedLayers t below f ls ls') : PluggedLayers t below f (l :: ls) (l :: ls')

/-- The first is what runs in the body of a block of `f`, as if that were a function of its own. The second is the same with what is around it: `t` in the function, and `below`. -/
inductive Plugged (t : List (Frame M.Op M.Ask)) (below : List (Layer (Tree.form M))) (f : M.Fn) : Conf (Tree.form M) → Conf (Tree.form M) → Prop where
  | self {now around v w} : Plugged t below f ⟨.function f (.inside now around v) w, []⟩ ⟨.function f (.inside now (around ++ t) v) w, below⟩
  | above {now ls ls'} (h : PluggedLayers t below f ls ls') : Plugged t below f ⟨now, ls⟩ ⟨now, ls'⟩

/-- The function has left the block: it goes on with what is around the block, or has ended. -/
inductive Left (P : Program (Tree.form M)) (t : List (Frame M.Op M.Ask)) (below : List (Layer (Tree.form M))) (f : M.Fn) : Conf (Tree.form M) → Prop where
  | goes {p q w} (hp : Over p) (h : Out t p q) : Left P t below f ⟨.function f q w, below⟩
  | ends {e w d} (h : goesBack P e w below = .next d) : Left P t below f d

section
variable {t : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {f : M.Fn}

theorem Plugged.world {c d : Conf (Tree.form M)} (h : Plugged t below f c d) : d.world mem = c.world mem := by cases h <;> rfl

theorem goesBack_plugged {ls ls' : List (Layer (Tree.form M))} (h : PluggedLayers t below f ls ls') (e : End M.Value) (w : M.World) :
    ∃ c d, goesBack P e w ls = .next c ∧ goesBack P e w ls' = .next d ∧ (Plugged t below f c d ∨ (∃ p, c = ⟨.function f p w, []⟩ ∧ Over p) ∧ Left P t below f d) := by
  cases h with
  | @bottom now around v =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    have ho := after_out t (now := now) (around := around) (v := v) e
    show Plugged t below f ⟨.function f (after (.inside now around v) e) w, []⟩ ⟨.function f (after (.inside now (around ++ t) v) e) w, below⟩ ∨
      (∃ p, (⟨.function f (after (.inside now around v) e) w, []⟩ : Conf (Tree.form M)) = ⟨.function f p w, []⟩ ∧ Over p) ∧
        Left P t below f ⟨.function f (after (.inside now (around ++ t) v) e) w, below⟩
    generalize after (.inside now around v) e = p, after (.inside now (around ++ t) v) e = q at ho
    cases p with
    | inside => cases ho with
      | inside => exact .inl .self
      | _ h => cases h
    | ends e => exact .inr ⟨⟨_, rfl, trivial⟩, .goes (p := .ends e) trivial ho⟩
    | stops => exact .inr ⟨⟨_, rfl, trivial⟩, .goes (p := .stops) trivial ho⟩
  | more h => rename_i l ls ls'; cases l with
    | function => exact ⟨_, _, rfl, rfl, .inl (.above h)⟩
    | instr => exact ⟨_, _, rfl, rfl, .inl (.above h)⟩

/-- A step in a block is one of its body, or the block is left. -/
theorem plugged_step {c d : Conf (Tree.form M)} (h : Plugged t below f c d) {d' : Conf (Tree.form M)} (hd : step P d = .next d') :
    (∃ c', step P c = .next c' ∧ Plugged t below f c' d') ∨ Left P t below f d' := by
  have back {ls ls'} (h : PluggedLayers t below f ls ls') {e w} (hc : step P c = goesBack P e w ls) (hd : goesBack P e w ls' = .next d') :
      (∃ c', step P c = .next c' ∧ Plugged t below f c' d') ∨ Left P t below f d' := by
    obtain ⟨c₁, d₁, h₁, h₂, h₃⟩ := goesBack_plugged (P := P) h e w
    rw [hd] at h₂; cases h₂
    exact h₃.imp (fun h => ⟨c₁, hc.trans h₁, h⟩) And.right
  cases h with
  | @self now around v w =>
    have ho := turn_out t (now := now) (around := around) (v := v)
    generalize hx : turn (.inside now around v) = x, hy : turn (.inside now (around ++ t) v) = y at ho
    cases ho with
    | @goes p q ho =>
      rw [step_goes hy] at hd; cases hd
      cases p with
      | inside => cases ho with
        | inside => exact .inl ⟨_, step_goes hx, .self⟩
        | _ h => cases h
      | ends e => exact .inr (.goes (p := .ends e) trivial ho)
      | stops => exact .inr (.goes (p := .stops) trivial ho)
    | runs => rw [step_runs hy] at hd; cases hd; exact .inl ⟨_, step_runs hx, .above .bottom⟩
    | ends => rw [step_ends hy] at hd; exact .inr (.ends hd)
    | stops => rw [step_stops hy] at hd; cases hd
  | @above now ls ls' h =>
    cases now with
    | function g p w =>
      cases hx : turn p with
      | goes p' => rw [step_goes hx] at hd; cases hd; exact .inl ⟨_, step_goes hx, .above h⟩
      | runs => rw [step_runs hx] at hd; cases hd; exact .inl ⟨_, step_runs hx, .above (.more h)⟩
      | ends => rw [step_ends hx] at hd; exact back h (step_ends hx) hd
      | stops => rw [step_stops hx] at hd; cases hd
    | instr g =>
      simp only [step] at hd
      cases hx : M.step g with
      | next => rw [hx] at hd; cases hd; exact .inl ⟨_, by simp only [step, hx], .above h⟩
      | needs => rw [hx] at hd; cases hd
      | calls => rw [hx] at hd; cases hd; exact .inl ⟨_, by simp only [step, hx], .above (.more h)⟩
      | ends => rw [hx] at hd; exact back h (by simp only [step, hx]) hd
      | stops => rw [hx] at hd; cases hd

/-- A function that has come to its end, or to where nothing is known, goes no further. -/
theorem over_rests {p : At M} (hp : Over p) {w : M.World} {n : Nat} {f' : M.Fn} {v : Vars M} {w' : M.World} (h : Steps P n ⟨.function f p w, []⟩ (bodyEnd f' v w')) : False := by
  cases h with
  | zero => exact hp
  | succ h => cases p with
    | inside => exact hp
    | ends e => rw [step_ends (show turn (.ends e) = .ends e from rfl)] at h; cases h
    | stops => rw [step_stops (show turn (.stops : At M) = .stops from rfl)] at h; cases h

/-- A step of the body of a block that comes to its end later is one in the block. -/
theorem step_plugged {c c' d : Conf (Tree.form M)} (h : Plugged t below f c d) (hc : step P c = .next c') {n : Nat} {v : Vars M} {w' : M.World}
    (hr : Steps P n c' (bodyEnd f v w')) : ∃ d', step P d = .next d' ∧ Plugged t below f c' d' := by
  have back {ls ls'} (h : PluggedLayers t below f ls ls') {e w} (hc : goesBack P e w ls = .next c') (hd : step P d = goesBack P e w ls') :
      ∃ d', step P d = .next d' ∧ Plugged t below f c' d' := by
    obtain ⟨c₁, d₁, h₁, h₂, h₃⟩ := goesBack_plugged (P := P) h e w
    rw [hc] at h₁; cases h₁
    rcases h₃ with h₃ | ⟨⟨p, rfl, hp⟩, _⟩
    · exact ⟨d₁, hd.trans h₂, h₃⟩
    · exact (over_rests hp hr).elim
  cases h with
  | @self now around v w =>
    have ho := turn_out t (now := now) (around := around) (v := v)
    generalize hx : turn (.inside now around v) = x, hy : turn (.inside now (around ++ t) v) = y at ho
    cases ho with
    | @goes p q ho =>
      rw [step_goes hx] at hc; cases hc
      cases p with
      | inside => cases ho with
        | inside => exact ⟨_, step_goes hy, .self⟩
        | _ h => cases h
      | ends e => exact (over_rests (p := .ends e) trivial hr).elim
      | stops => exact (over_rests (p := .stops) trivial hr).elim
    | runs => rw [step_runs hx] at hc; cases hc; exact ⟨_, step_runs hy, .above .bottom⟩
    | ends => rw [step_ends hx] at hc; cases hc
    | stops => rw [step_stops hx] at hc; cases hc
  | @above now ls ls' h =>
    cases now with
    | function g p w =>
      cases hx : turn p with
      | goes p' => rw [step_goes hx] at hc; cases hc; exact ⟨_, step_goes hx, .above h⟩
      | runs => rw [step_runs hx] at hc; cases hc; exact ⟨_, step_runs hx, .above (.more h)⟩
      | ends => rw [step_ends hx] at hc; exact back h hc (step_ends hx)
      | stops => rw [step_stops hx] at hc; cases hc
    | instr g =>
      simp only [step] at hc
      cases hx : M.step g with
      | next => rw [hx] at hc; cases hc; exact ⟨_, by simp only [step, hx], .above h⟩
      | needs => rw [hx] at hc; cases hc
      | calls => rw [hx] at hc; cases hc; exact ⟨_, by simp only [step, hx], .above (.more h)⟩
      | ends => rw [hx] at hc; exact back h hc (by simp only [step, hx])
      | stops => rw [hx] at hc; cases hc

end

/-! ## The blocks that are open -/

/-- What is around the block has no open block, so after the block there is none. -/
theorem out_open {s : Scope M.Ask} {tail : List (Frame M.Op M.Ask)} (hf : framesFlat tail = true) {p q : At M} (hp : Over p) (h : Out (.scope s :: tail) p q) :
    (openAt q).Sublist (openBlocks tail) := by
  have of {v : Vars M} {p : At M} (h : LessOf tail v p) : (openAt p).Sublist (openBlocks tail) := by
    cases p with
    | inside => exact h.2.2.1
    | _ => exact List.nil_sublist _
  cases h with
  | inside => exact hp.elim
  | stops | ends => exact List.nil_sublist _
  | give => exact List.nil_sublist _
  | @done _ v _ =>
    unfold done
    split
    · exact of (done_less tail v hf)
    · split
      · exact List.nil_sublist _
      · split
        · split <;> exact List.nil_sublist _
        · exact of (done_less tail v hf)
  | @throws _ a v _ => exact of (throws_less tail v a hf)
  | @breaks _ l v _ => exact of (breaks_less l tail v hf)
  | @continues _ l v _ => exact of (continues_less l tail v hf)

/-- No function that is running is in a block. -/
def Outside (c : Conf (Tree.form M)) : Prop := ∀ fp ∈ fns c, openAt fp.2 = []

/-- There is no block in the code that is left. -/
def FreeAt (p : At M) : Prop := blocksAt p = [] ∧ openAt p = [] ∧ match p with
  | .inside now around _ => nowFlat now = true ∧ framesFlat around = true
  | _ => True

def Free (c : Conf (Tree.form M)) : Prop := ∀ fp ∈ fns c, FreeAt fp.2

theorem FreeAt.less {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v v₀ : Vars M} {W : List Nat} {p : At M} (h : FreeAt (.inside now around v))
    (hl : Less (codeBlocks now around) (openBlocks around) W v₀ p) : FreeAt p := by
  cases p with
  | inside => exact ⟨List.sublist_nil.1 (h.1 ▸ hl.1), List.sublist_nil.1 (h.2.1 ▸ hl.2.2.1), hl.2.1⟩
  | _ => exact ⟨rfl, rfl, trivial⟩

theorem FreeAt.turn {p p' : At M} (h : FreeAt p) (ht : turn p = .goes p') : FreeAt p' := by
  cases p with
  | inside now around v =>
    rcases turn_less h.2.2.1 h.2.2.2 ht with ⟨s, body, rest, rfl, _⟩ | hl
    · have := h.1; cases this
    · exact h.less hl
  | ends | stops => cases ht

theorem FreeAt.after {p : At M} (h : FreeAt p) (e : End M.Value) : FreeAt (after p e) := by
  cases p with
  | inside now around v => exact h.less (after_less h.2.2.2 e)
  | ends | stops => cases e <;> exact ⟨rfl, rfl, trivial⟩

/-- What holds of the places of all functions that are running holds after a step, when it's so for a function that begins, after a turn, and when an instruction has ended. -/
theorem fns_step {S : At M → Prop} {c c' : Conf (Tree.form M)} (h : ∀ fp ∈ fns c, S fp.2) (hs : step P c = .next c')
    (enter : ∀ g f vs u, c.now = .instr g → M.step g = .calls f vs u → S ((Tree.form M).enter (P f) vs)) (hturn : ∀ f p w p', c.now = .function f p w → turn p = .goes p' → S p')
    (hafter : ∀ p e, S p → S (after p e)) : ∀ fp ∈ fns c', S fp.2 := by
  have back {e w b} (h : ∀ fp ∈ layerFns b, S fp.2) (hs : goesBack P e w b = .next c') : ∀ fp ∈ fns c', S fp.2 := by
    rcases goesBack_fns hs with h' | ⟨f, p, rest, h', h''⟩
    · rw [h']; exact h
    · rw [h'']; rw [h'] at h
      intro fp hfp
      rcases List.mem_cons.1 hfp with rfl | hfp
      · exact hafter p e (h _ List.mem_cons_self)
      · exact h fp (List.mem_cons_of_mem _ hfp)
  obtain ⟨now, b⟩ := c
  cases now with
  | function f p w =>
    have hb : ∀ fp ∈ layerFns b, S fp.2 := fun fp hfp => h fp (List.mem_cons_of_mem _ hfp)
    cases hx : turn p with
    | goes p' =>
      rw [step_goes hx] at hs; cases hs
      intro fp hfp
      rcases List.mem_cons.1 hfp with rfl | hfp
      · exact hturn f p w p' rfl hx
      · exact hb fp hfp
    | runs => rw [step_runs hx] at hs; cases hs; exact h
    | ends => rw [step_ends hx] at hs; exact back hb hs
    | stops => rw [step_stops hx] at hs; cases hs
  | instr g =>
    simp only [step] at hs
    cases hx : M.step g with
    | next => rw [hx] at hs; cases hs; exact h
    | needs => rw [hx] at hs; cases hs
    | calls f vs u =>
      rw [hx] at hs; cases hs
      intro fp hfp
      rcases List.mem_cons.1 hfp with rfl | hfp
      · exact enter g f vs u rfl hx
      · exact h fp hfp
    | ends => rw [hx] at hs; exact back h hs
    | stops => rw [hx] at hs; cases hs

/-- A block calls only functions that have no blocks. -/
theorem free_step (hflat : ∀ f, stmtsFlat (P f).body = true) {c c' : Conf (Tree.form M)} (h : Free c) (hs : step P c = .next c')
    (hcalls : ∀ g f vs u, c.now = .instr g → M.step g = .calls f vs u → stmtsBlocks (P f).body = []) : Free c' := by
  refine fns_step h hs (fun g f vs u hg hc => ⟨?_, rfl, hflat f, rfl⟩) (fun f p w p' hn ht => ?_) fun p e h => h.after e
  · show stmtsBlocks (P f).body ++ [] = []; rw [hcalls g f vs u hg hc]; rfl
  · obtain ⟨now, b⟩ := c
    simp only at hn; subst hn
    exact (h (f, p) List.mem_cons_self).turn ht

/-- Outside of blocks, a step that doesn't begin one stays outside. -/
theorem outside_step {c c' : Conf (Tree.form M)} (h : Outside c) (hc : ∀ fp ∈ fns c, Code P fp.1 fp.2) (hs : step P c = .next c')
    (hb : ∀ f w s body rest around v, c.now ≠ .function f (.inside (.stmts (.scope s body :: rest)) around v) w) : Outside c' := by
  have sub {xs : List (Scope M.Ask)} (h : xs.Sublist []) : xs = [] := List.sublist_nil.1 h
  have hflat : ∀ fp ∈ fns c, openAt fp.2 = [] ∧ match fp.2 with | .inside _ around _ => framesFlat around = true | _ => True := by
    intro fp hfp
    refine ⟨h fp hfp, ?_⟩
    have := (hc fp hfp).2
    split
    · next hp => rw [hp] at this; exact this.2
    · trivial
  have := fns_step (S := fun p => openAt p = [] ∧ match p with | .inside _ around _ => framesFlat around = true | _ => True) hflat hs
    (fun g f vs u _ _ => ⟨rfl, rfl⟩) (fun f p w p' hn ht => ?_) fun p e hp => ?_
  · exact fun fp hfp => (this fp hfp).1
  · obtain ⟨now, b⟩ := c
    simp only at hn; subst hn
    have hc := (hc (f, p) List.mem_cons_self).turn ht fun s body rest around v e => hb f w s body rest around v (congrArg (Now.function (F := Tree.form M) f · w) e)
    refine ⟨sub (by have := hc.2.2; rwa [h (f, p) List.mem_cons_self] at this), ?_⟩
    have := hc.1.2
    cases p' with
    | inside => exact this.2
    | _ => trivial
  · cases p with
    | inside now around v =>
      have hl := after_less (now := now) (v := v) hp.2 e
      generalize after (.inside now around v) e = q at hl
      cases q with
      | inside => exact ⟨sub (by have := hl.2.2.1; rwa [show openBlocks around = [] from hp.1] at this), hl.2.1.2⟩
      | _ => exact ⟨rfl, trivial⟩
    | ends | stops => cases e <;> exact ⟨rfl, trivial⟩

theorem left_outside {s : Scope M.Ask} {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {below : List (Layer (Tree.form M))} {f : M.Fn}
    (hf : stmtsFlat rest = true ∧ framesFlat around = true) (ha : openBlocks around = []) (hb : ∀ fp ∈ layerFns below, openAt fp.2 = [] ∧ Code P fp.1 fp.2)
    {d : Conf (Tree.form M)} (h : Left P (frames s rest around) below f d) : Outside d := by
  cases h with
  | @goes p q w hp ho =>
    intro fp hfp
    rcases List.mem_cons.1 hfp with rfl | hfp
    · have := out_open (tail := .stmts rest :: around) (framesFlat_cons.2 ⟨hf.1, hf.2⟩) hp ho
      exact List.sublist_nil.1 (by rwa [show openBlocks (Frame.stmts rest :: around) = [] from ha] at this)
    · exact (hb fp hfp).1
  | @ends e w d h =>
    rcases goesBack_fns h with h' | ⟨f', p, rest', h', h''⟩
    · intro fp hfp; rw [h'] at hfp; exact (hb fp hfp).1
    · intro fp hfp
      rw [h''] at hfp; rw [h'] at hb
      rcases List.mem_cons.1 hfp with rfl | hfp
      · obtain ⟨ho, hc⟩ := hb (f', p) List.mem_cons_self
        exact List.sublist_nil.1 (by have := (hc.after e).2.2; rwa [ho] at this)
      · exact (hb fp (List.mem_cons_of_mem _ hfp)).1

end ReactCompiler.Blocks
