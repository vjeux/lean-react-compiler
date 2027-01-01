import ReactCompiler.Blocks.Steady
import ReactCompiler.Follow

/-!
# What holds while a program runs beside one that remembers

The first run is one of the source, with reuse. The second one remembers. They are in the same place of the same code, and the first one may have more garbage. This module says what
holds of the two at any time (`Common`), and that it still does after a step that both make.
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

/-! ## What a step of a function is -/

section
variable {f : M.Fn} {p : At M} {u : M.World} {b : List (Layer (Tree.form M))}

theorem step_goes {p' : At M} (h : turn p = .goes p') : step P ⟨.function f p u, b⟩ = .next ⟨.function f p' u, b⟩ := by
  simp only [step, show (Tree.form M).turn (P f) p = _ from h]
theorem step_runs {op : M.Op} {vs : List M.Value} (h : turn p = .runs op vs) : step P ⟨.function f p u, b⟩ = .next ⟨.instr (M.start op vs u), .function f p :: b⟩ := by
  simp only [step, show (Tree.form M).turn (P f) p = _ from h]
theorem step_ends {e : End M.Value} (h : turn p = .ends e) : step P ⟨.function f p u, b⟩ = goesBack P e u b := by
  simp only [step, show (Tree.form M).turn (P f) p = _ from h]
theorem step_stops (h : turn p = .stops) : step P ⟨.function f p u, b⟩ = .stopped := by
  simp only [step, show (Tree.form M).turn (P f) p = _ from h]

end

/-! ## The two are alike -/

/-- A value of the first run is like one of the second run, and it has no object that isn't there. -/
def Both (L : Likeness M) (mem : Memory M) (m : L.Match) (u : M.World) (v v' : M.Value) : Prop := L.value m v v' ∧ Only mem.onValue (mem.Has u) v

theorem both_pairs {m : L.Match} {u : M.World} {vs ws : List M.Value} :
    Pairs (Both L mem m u) vs ws ↔ Pairs (L.value m) vs ws ∧ ∀ v ∈ vs, Only mem.onValue (mem.Has u) v := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil, fun _ h => by cases h⟩
    | cons h _ ih =>
      refine ⟨.cons h.1 ih.1, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h.2
      · exact ih.2 v hv
  · rintro ⟨h, hs⟩
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h, hs _ List.mem_cons_self⟩ (ih fun v hv => hs v (List.mem_cons_of_mem _ hv))

theorem both_end {m : L.Match} {u : M.World} {d e : End M.Value} : End.Alike (Both L mem m u) d e ↔ End.Alike (L.value m) d e ∧ Only mem.onValue (mem.Has u) d.val := by
  constructor
  · intro h
    cases h with
    | value h => exact ⟨.value h.1, h.2⟩
    | thrown h => exact ⟨.thrown h.1, h.2⟩
  · rintro ⟨h, hs⟩
    cases h with
    | value h => exact .value ⟨h, hs⟩
    | thrown h => exact .thrown ⟨h, hs⟩

theorem both_agrees (hL : L.Lawful) (hF : F.Lawful) (m : L.Match) (u : M.World) : Agrees (Both L mem m u) where
  answer a h := hL.answer a (both_pairs.1 h).1
  undefined := ⟨hL.undefined m, hF.undefined_only _⟩
  parts h := both_pairs.2 ⟨hL.parts h.1, hF.parts_only h.2⟩

theorem Both.later (hL : L.Lawful) {m n : L.Match} (hn : L.later m n) {u u' : M.World} (hh : ∀ r, mem.Has u r → mem.Has u' r) {v v' : M.Value} (h : Both L mem m u v v') :
    Both L mem n u' v v' := ⟨hL.value_later hn h.1, h.2.mono hh⟩

inductive LayerBoth (L : Likeness M) (mem : Memory M) (m : L.Match) (u : M.World) : Layer (Tree.form M) → Layer (Tree.form M) → Prop where
  | function {f p q} (h : AtRel (Both L mem m u) p q) : LayerBoth L mem m u (.function f p) (.function f q)
  | instr {g h} (hw : L.waiting m g h) (hg : Only mem.onWaiting (mem.Has u) g) : LayerBoth L mem m u (.instr g) (.instr h)

inductive ConfBoth (L : Likeness M) (F : Footing mem) (m : L.Match) : Conf (Tree.form M) → Conf (Tree.form M) → Prop where
  | function {f p q u w b b'} (h : AtRel (Both L mem m u) p q) (hw : L.world m u w) (hu : mem.Whole u) (hb : Pairs (LayerBoth L mem m u) b b') :
      ConfBoth L F m ⟨.function f p u, b⟩ ⟨.function f q w, b'⟩
  | instr {g h b b'} (hg : L.going m g h) (hu : F.whole g) (hb : Pairs (LayerBoth L mem m (mem.world g)) b b') : ConfBoth L F m ⟨.instr g, b⟩ ⟨.instr h, b'⟩

theorem LayerBoth.later (hL : L.Lawful) {m n : L.Match} (hn : L.later m n) {u u' : M.World} (hh : ∀ r, mem.Has u r → mem.Has u' r) {b b' : List (Layer (Tree.form M))}
    (h : Pairs (LayerBoth L mem m u) b b') : Pairs (LayerBoth L mem n u') b b' := by
  refine h.mono fun l l' hl => ?_
  cases hl with
  | function h => exact .function (h.mono fun _ _ => .later hL hn hh)
  | instr hw hg => exact .instr (hL.waiting_later hn hw) (hg.mono hh)

/-- What a step of the second run comes to for the first one. -/
inductive StepBoth (L : Likeness M) (F : Footing mem) (P : Program (Tree.form M)) (m : L.Match) (c : Conf (Tree.form M)) : Stage (Tree.form M) → Prop where
  | next {c' d' n} (h : step P c = .next c') (hn : L.later m n) (hc : ConfBoth L F n c' d') : StepBoth L F P m c (.next d')
  | needs {g h k l} (hs : step P c = .needs g k) (hg : L.going m g h)
      (hk : ∀ x, (k x = none ∧ l x = none) ∨ ∃ c' d' n, k x = some c' ∧ l x = some d' ∧ L.later m n ∧ ConfBoth L F n c' d') : StepBoth L F P m c (.needs h l)
  | ended {d e u w n} (h : step P c = .ended d u) (he : End.Alike (L.value n) d e) (hw : L.world n u w) : StepBoth L F P m c (.ended e w)
  | stops {s} (h : step P c = .stopped) : StepBoth L F P m c s

section
variable (hL : L.Lawful) (hF : F.Lawful)
include hL hF

theorem goesBack_both {m : L.Match} {u w : M.World} {b b' : List (Layer (Tree.form M))} (hb : Pairs (LayerBoth L mem m u) b b') {d e : End M.Value}
    (he : End.Alike (L.value m) d e) (hd : Only mem.onValue (mem.Has u) d.val) (hw : L.world m u w) (hu : mem.Whole u) :
    (∃ c d', goesBack P d u b = .next c ∧ goesBack P e w b' = .next d' ∧ ConfBoth L F m c d') ∨ goesBack P d u b = .ended d u ∧ goesBack P e w b' = .ended e w := by
  cases hb with
  | nil => exact .inr ⟨rfl, rfl⟩
  | cons hl hb =>
    refine .inl ?_
    cases hl with
    | function hp => exact ⟨_, _, rfl, rfl, .function (after_rel (both_agrees hL hF m u) hp (both_end.2 ⟨he, hd⟩)) hw hu hb⟩
    | @instr g h hwt hg => exact ⟨_, _, rfl, rfl, .instr (hL.back hwt he hw) (hF.back_whole hg hu hd) (by rw [hF.world_back]; exact hb)⟩

/-- Both make the same step, or nothing is known of the first one. -/
theorem step_both {m : L.Match} {c d : Conf (Tree.form M)} (hc : ConfBoth L F m c d) : StepBoth L F P m c (step P d) := by
  cases hc with
  | @function f p q u w b b' hp hw hu hb =>
    have ht := turn_rel (both_agrees hL hF m u) hp
    generalize hx : turn p = x, hy : turn q = y at ht
    cases ht with
    | goes hp' => rw [step_goes hy]; exact .next (step_goes hx) (hL.refl m) (.function hp' hw hu hb)
    | @runs op vs ws hvs =>
      obtain ⟨hvs, hv⟩ := both_pairs.1 hvs
      rw [step_runs hy]
      exact .next (step_runs hx) (hL.refl m) (.instr (hL.start op hvs hw) (hF.start_whole hu hv) (by rw [hF.world_start]; exact .cons (.function hp) hb))
    | ends he =>
      obtain ⟨he, hd⟩ := both_end.1 he
      rw [step_ends hy]
      rcases goesBack_both hL hF (P := P) hb he hd hw hu with ⟨c, d', h₁, h₂, hcd⟩ | ⟨h₁, h₂⟩
      · rw [h₂]; exact .next ((step_ends hx).trans h₁) (hL.refl m) hcd
      · rw [h₂]; exact .ended ((step_ends hx).trans h₁) he hw
    | stops => exact .stops (step_stops hx)
  | @instr g h b b' hg hu hb =>
    have hst := hL.step hg
    have has {p w} (hp : M.step g = p) (hw : p.world? mem = some w) (r : mem.Ref) (hr : mem.Has (mem.world g) r) : mem.Has w r := hF.step_has (by rw [hp]; exact hw) hr
    simp only [step]
    have hs : step P ⟨.instr g, b⟩ = (match M.step g with
      | .next g' => .next ⟨.instr g', b⟩
      | .needs k => .needs g fun x => (k x).map fun g' => ⟨.instr g', b⟩
      | .calls f args w => .next ⟨.function f ((Tree.form M).enter (P f) args) w, .instr g :: b⟩
      | .ends e w => goesBack P e w b
      | .stops => .stopped) := rfl
    cases hn : M.step g with
    | next g' =>
      rw [hn] at hst hs
      generalize M.step h = y at hst ⊢
      cases hst with
      | next hl hg' => exact .next hs hl (.instr hg' (hF.next_whole hu hn) (LayerBoth.later hL hl (has hn rfl) hb))
    | needs k =>
      rw [hn] at hst hs
      generalize M.step h = y at hst ⊢
      cases hst with
      | needs hk =>
        refine .needs hs hg fun x => ?_
        rcases hk x with ⟨h₁, h₂⟩ | ⟨n, g', h', h₁, h₂, hl, hg'⟩
        · exact .inl ⟨by rw [h₁]; rfl, by rw [h₂]; rfl⟩
        · exact .inr ⟨⟨.instr g', b⟩, ⟨.instr h', b'⟩, n, by rw [h₁]; rfl, by rw [h₂]; rfl, hl,
            .instr hg' (hF.needs_whole hu hn h₁) (LayerBoth.later hL hl (fun r => hF.needs_has hn h₁) hb)⟩
    | calls f vs u =>
      rw [hn] at hst hs
      generalize M.step h = y at hst ⊢
      cases hst with
      | calls hl hvs hw hwt =>
        obtain ⟨hwu, hv, hwg⟩ := hF.calls_whole hu hn
        exact .next hs hl (.function (.inside (VarsRel.setAll _ (fun _ _ => .none) (both_pairs.2 ⟨hvs, hv⟩))) hw hwu
          (.cons (.instr hwt hwg) (LayerBoth.later hL hl (has hn rfl) hb)))
    | ends e u =>
      rw [hn] at hst hs
      generalize M.step h = y at hst ⊢
      cases hst with
      | @ends n _ e' _ w hl he hw =>
        obtain ⟨hwu, hd⟩ := hF.ends_whole hu hn
        rcases goesBack_both hL hF (P := P) (LayerBoth.later hL hl (has hn rfl) hb) he hd hw hwu with ⟨c, d', h₁, h₂, hcd⟩ | ⟨h₁, h₂⟩
        · simp only at hs ⊢; rw [h₂]; exact .next (hs.trans h₁) hl hcd
        · simp only at hs ⊢; rw [h₂]; exact .ended (hs.trans h₁) he hw
    | stops => rw [hn] at hs; exact .stops hs

end

/-! ## The calls that are running -/

def layerFns : List (Layer (Tree.form M)) → List (M.Fn × At M)
  | [] => []
  | .function f p :: b => (f, p) :: layerFns b
  | .instr _ :: b => layerFns b

/-- The functions that are running, each with its place, the innermost first. -/
def fns : Conf (Tree.form M) → List (M.Fn × At M)
  | ⟨.function f p _, b⟩ => (f, p) :: layerFns b
  | ⟨.instr _, b⟩ => layerFns b

/-- The blocks in the code that is left. -/
def blocksAt : At M → List (Scope M.Ask × List (Stmt M.Op M.Ask))
  | .inside now around _ => codeBlocks now around
  | _ => []

/-- The blocks that the function is in. -/
def openAt : At M → List (Scope M.Ask)
  | .inside _ around _ => openBlocks around
  | _ => []

/-- The code that is left is a part of the function's body. -/
def Code (P : Program (Tree.form M)) (f : M.Fn) (p : At M) : Prop :=
  (blocksAt p).Sublist (stmtsBlocks (P f).body) ∧ match p with
    | .inside now around _ => nowFlat now = true ∧ framesFlat around = true
    | _ => True

theorem Code.less {f : M.Fn} {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v v₀ : Vars M} {os : List (Scope M.Ask)} {W : List Nat} {p : At M}
    (h : Code P f (.inside now around v)) (hl : Less (codeBlocks now around) os W v₀ p) : Code P f p ∧ (blocksAt p).Sublist (codeBlocks now around) ∧ (openAt p).Sublist os := by
  cases p with
  | inside => exact ⟨⟨hl.1.trans h.1, hl.2.1⟩, hl.1, hl.2.2.1⟩
  | _ => exact ⟨⟨List.nil_sublist _, trivial⟩, List.nil_sublist _, List.nil_sublist _⟩

/-- A turn that doesn't begin a block. -/
theorem Code.turn {f : M.Fn} {p p' : At M} (h : Code P f p) (ht : turn p = .goes p') (hb : ∀ s body rest around v, p ≠ .inside (.stmts (.scope s body :: rest)) around v) :
    Code P f p' ∧ (blocksAt p').Sublist (blocksAt p) ∧ (openAt p').Sublist (openAt p) := by
  cases p with
  | inside now around v =>
    rcases turn_less h.2.1 h.2.2 ht with ⟨s, body, rest, rfl, _⟩ | hl
    · exact absurd rfl (hb s body rest around v)
    · exact h.less hl
  | ends | stops => cases ht

theorem Code.after {f : M.Fn} {p : At M} (h : Code P f p) (e : End M.Value) :
    Code P f (after p e) ∧ (blocksAt (after p e)).Sublist (blocksAt p) ∧ (openAt (after p e)).Sublist (openAt p) := by
  cases p with
  | inside now around v => exact h.less (after_less h.2.2 e)
  | ends | stops => cases e <;> exact ⟨⟨List.nil_sublist _, trivial⟩, List.nil_sublist _, List.nil_sublist _⟩

/-- An entry of a cache of the second run goes together with a run of the block in the first one. -/
def EntryOK (L : Likeness M) (m : L.Match) (r : Ran M) (e : Entry M) : Prop :=
  ∃ v, dependencies r.scope v = some e.deps ∧ e.gives = (outputs r.scope).map v ∧ VarsRel (L.value m) (scopeReads r.scope) r.vars' v

theorem EntryOK.later (hL : L.Lawful) {m n : L.Match} (hn : L.later m n) {r : Ran M} {e : Entry M} (h : EntryOK L m r e) : EntryOK L n r e := by
  obtain ⟨v, h₁, h₂, h₃⟩ := h
  exact ⟨v, h₁, h₂, fun x hx => (h₃ x hx).mono fun _ _ => hL.value_later hn⟩

section
variable (L : Likeness M) (mem : Memory M) (P : Program (Tree.form M)) (near : M.World → M.World → Prop)

/-- What holds of one call: `c` is what the first run remembers of it, and `κ` is its cache in the second one. `D` are the blocks that it has begun. They are not in the code that is
left. -/
structure CallOK (ℓ : List (Ran M)) (made : M.Fn → mem.Ref → Prop) (w : M.World) (m : L.Match) (fp : M.Fn × At M) (c : Call mem) (κ : M.World × Cache M) (D : Nat → Prop) : Prop where
  code : Code P fp.1 fp.2
  begun : ∀ b ∈ blocksAt fp.2, ¬D b.1.id
  /-- What stands for the objects of this call comes from runs of blocks that this call has begun. -/
  reused : ∀ t, c.reused t → ∃ r ∈ ℓ, r.f = fp.1 ∧ D r.scope.id ∧ r.New mem t
  /-- An entry is from a call that has ended, or the block is one that this call has begun. -/
  entries : ∀ b e, κ.2 b = some e → ∃ r ∈ ℓ, EntryOK L m r e ∧ r.f = fp.1 ∧ r.scope.id = b ∧ (near r.call c.began ∨ r.call = c.began) ∧
    ((∀ t, r.New mem t → made fp.1 t) ∨ D b ∧ ∀ t, mem.Has c.began t → mem.Has r.world t)
  began : ∃ n, L.world n c.began κ.1
  has : ∀ t, mem.Has c.began t → mem.Has w t

/-- The same of all calls. -/
inductive CallsOK (ℓ : List (Ran M)) (made : M.Fn → mem.Ref → Prop) (w : M.World) (m : L.Match) : List (M.Fn × At M) → List (Call mem) → List (M.World × Cache M) → Prop where
  | nil : CallsOK ℓ made w m [] [] []
  | cons {fp c κ D fps cs κs} (h : CallOK L mem P near ℓ made w m fp c κ D) (hs : CallsOK ℓ made w m fps cs κs) : CallsOK ℓ made w m (fp :: fps) (c :: cs) (κ :: κs)

/-- What holds of the caches that ended calls have left. -/
def LeftOK (ℓ : List (Ran M)) (made : M.Fn → mem.Ref → Prop) (m : L.Match) (left : M.Fn → M.World → Cache M → Prop) : Prop :=
  ∀ f u κ, left f u κ → ∃ v n, L.world n v u ∧ ∀ b e, κ b = some e → ∃ r ∈ ℓ, EntryOK L m r e ∧ r.f = f ∧ r.scope.id = b ∧ (near r.call v ∨ r.call = v) ∧ ∀ t, r.New mem t → made f t

end

section
variable {near : M.World → M.World → Prop} {ℓ ℓ' : List (Ran M)} {made made' : M.Fn → mem.Ref → Prop} {w w' : M.World} {m n : L.Match}

theorem CallOK.later (hL : L.Lawful) (hℓ : ∀ r ∈ ℓ, r ∈ ℓ') (hm : ∀ f t, made f t → made' f t) (hw : ∀ t, mem.Has w t → mem.Has w' t) (hn : L.later m n) {fp : M.Fn × At M}
    {c : Call mem} {κ : M.World × Cache M} {D : Nat → Prop} (h : CallOK L mem P near ℓ made w m fp c κ D) : CallOK L mem P near ℓ' made' w' n fp c κ D where
  code := h.code
  begun := h.begun
  reused t ht := by obtain ⟨r, hr, h⟩ := h.reused t ht; exact ⟨r, hℓ r hr, h⟩
  entries b e he := by
    obtain ⟨r, hr, h₁, h₂, h₃, h₄, h₅⟩ := h.entries b e he
    exact ⟨r, hℓ r hr, h₁.later hL hn, h₂, h₃, h₄, h₅.imp_left fun h t ht => hm _ _ (h t ht)⟩
  began := h.began
  has t ht := hw t (h.has t ht)

theorem CallsOK.later (hL : L.Lawful) (hℓ : ∀ r ∈ ℓ, r ∈ ℓ') (hm : ∀ f t, made f t → made' f t) (hw : ∀ t, mem.Has w t → mem.Has w' t) (hn : L.later m n)
    {fps : List (M.Fn × At M)} {cs : List (Call mem)} {κs : List (M.World × Cache M)} (h : CallsOK L mem P near ℓ made w m fps cs κs) : CallsOK L mem P near ℓ' made' w' n fps cs κs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.later hL hℓ hm hw hn) ih

theorem LeftOK.later (hL : L.Lawful) (hℓ : ∀ r ∈ ℓ, r ∈ ℓ') (hm : ∀ f t, made f t → made' f t) (hn : L.later m n) {left : M.Fn → M.World → Cache M → Prop}
    (h : LeftOK L mem near ℓ made m left) : LeftOK L mem near ℓ' made' n left := fun f u κ hκ => by
  obtain ⟨v, n', hv, h⟩ := h f u κ hκ
  refine ⟨v, n', hv, fun b e he => ?_⟩
  obtain ⟨r, hr, h₁, h₂, h₃, h₄, h₅⟩ := h b e he
  exact ⟨r, hℓ r hr, h₁.later hL hn, h₂, h₃, h₄, fun t ht => hm _ _ (h₅ t ht)⟩

/-- Less is left, and nothing else has changed. -/
theorem CallOK.place {fp : M.Fn × At M} {c : Call mem} {κ : M.World × Cache M} {D : Nat → Prop} (h : CallOK L mem P near ℓ made w m fp c κ D) {p : At M} (hc : Code P fp.1 p)
    (hb : (blocksAt p).Sublist (blocksAt fp.2)) : CallOK L mem P near ℓ made w m (fp.1, p) c κ D :=
  { h with code := hc, begun := fun b hb' => h.begun b (hb.subset hb') }

/-! ### After a step -/

theorem goesBack_fns {e : End M.Value} {u : M.World} {b : List (Layer (Tree.form M))} {c : Conf (Tree.form M)} (h : goesBack P e u b = .next c) :
    fns c = layerFns b ∨ ∃ f p rest, layerFns b = (f, p) :: rest ∧ fns c = (f, after p e) :: rest := by
  unfold goesBack at h
  split at h <;> cases h
  · exact .inr ⟨_, _, _, rfl, rfl⟩
  · exact .inl rfl

theorem goesBack_world (hF : F.Lawful) {e : End M.Value} {u : M.World} {b : List (Layer (Tree.form M))} {c : Conf (Tree.form M)} (h : goesBack P e u b = .next c) : c.world mem = u := by
  unfold goesBack at h
  split at h <;> cases h
  · rfl
  · exact hF.world_back _ _ _

/-- What a program with blocks has to be like, and what React has to keep to when it gives a cache to a call. -/
structure Setup (L : Likeness M) (mem : Memory M) (P : Program (Tree.form M)) (near : M.World → M.World → Prop) : Prop where
  flat : ∀ f, stmtsFlat (P f).body = true
  ids : ∀ f, ((stmtsBlocks (P f).body).map (·.1.id)).Nodup
  near_trans : ∀ {u v w}, near u v → near v w → near u w
  near_alike : ∀ {m n u u' w w'}, L.world m u u' → L.world n w w' → near u' w' → near u w

section
variable (hL : L.Lawful) (hF : F.Lawful) (hP : Setup L mem P near)
include hL hF hP

/-- After a step of an instruction. -/
theorem calls_instr {g h : M.Going} {b b' : List (Layer (Tree.form M))} (hc : ConfBoth L F m ⟨.instr g, b⟩ ⟨.instr h, b'⟩) {c' d' : Conf (Tree.form M)}
    (hs : step P ⟨.instr g, b⟩ = .next c') (hd : step P ⟨.instr h, b'⟩ = .next d') (hn : L.later m n) (hc' : ConfBoth L F n c' d') {o : Past mem} {k : Caches M} {κ : Cache M}
    (hg : k.Gives near ⟨.instr h, b'⟩ κ) (hk : CallsOK L mem P near ℓ o.made (mem.world g) m (layerFns b) o.calls k.now) (hl : LeftOK L mem near ℓ o.made m k.left) :
    CallsOK L mem P near ℓ (o.after P ⟨.instr g, b⟩).made (c'.world mem) n (fns c') (o.after P ⟨.instr g, b⟩).calls (k.after κ ⟨.instr h, b'⟩).now ∧
      LeftOK L mem near ℓ (o.after P ⟨.instr g, b⟩).made n (k.after κ ⟨.instr h, b'⟩).left := by
  have has := fun r => step_has hF hs (r := r)
  have hk := hk.later hL (ℓ' := ℓ) (made' := o.made) (fun _ h => h) (fun _ _ h => h) has hn
  have hl := hl.later hL (ℓ' := ℓ) (made' := o.made) (fun _ h => h) (fun _ _ h => h) hn
  obtain ⟨calls, made, kept⟩ := o
  obtain ⟨now, left⟩ := k
  simp only at hk hl
  cases hc with
  | instr hgo hu hb =>
  have hst := hL.step hgo
  simp only [step] at hs hd
  simp only [Past.after, Caches.after]
  cases hp : M.step g with
  | next g' =>
    rw [hp] at hst hs
    generalize hq : M.step h = y at hst hd
    cases hst with
    | next => cases hs; exact ⟨hk, hl⟩
  | needs => rw [hp] at hs; cases hs
  | stops => rw [hp] at hs; cases hs
  | calls f vs u =>
    rw [hp] at hst hs
    generalize hq : M.step h = y at hst hd
    cases hst with
    | @calls n' _ _ ws _ w hn' hvs hw hwt =>
      cases hs
      refine ⟨.cons (D := fun _ => False) ⟨⟨?_, hP.flat f, rfl⟩, fun _ _ h => h, fun _ h => h.elim, fun i e he => ?_, ⟨n', hw⟩, fun _ h => h⟩ hk, hl⟩
      · show (stmtsBlocks (P f).body ++ []).Sublist _; rw [List.append_nil]; exact .refl _
      -- an entry of the cache that React gives
      rcases hg h rfl f ws w hq with rfl | ⟨u', hu', hnear⟩
      · cases he
      · obtain ⟨v, n'', hv, h⟩ := hl f u' κ hu'
        obtain ⟨r, hr, h₁, h₂, h₃, h₄, h₅⟩ := h i e he
        have : near v u := hP.near_alike hv hw hnear
        exact ⟨r, hr, h₁, h₂, h₃, .inl (h₄.elim (fun h => hP.near_trans h this) fun h => h ▸ this), .inl h₅⟩
  | ends e u =>
    rw [hp] at hst hs
    generalize hq : M.step h = y at hst hd
    cases hst with
    | ends =>
      refine ⟨?_, hl⟩
      rcases goesBack_fns hs with h | ⟨f, p, rest, h, h'⟩
      · rw [h]; exact hk
      · rw [h] at hk; rw [h']
        cases hk with
        | cons h₁ h₂ => exact .cons (h₁.place (h₁.code.after e).1 (h₁.code.after e).2.1) h₂

/-- After a step of a function that begins no block and is not at the end of one. -/
theorem calls_function {f : M.Fn} {p q : At M} {u w : M.World} {b b' : List (Layer (Tree.form M))} (hc : ConfBoth L F m ⟨.function f p u, b⟩ ⟨.function f q w, b'⟩)
    {c' d' : Conf (Tree.form M)} (hs : step P ⟨.function f p u, b⟩ = .next c') (hd : step P ⟨.function f q w, b'⟩ = .next d') (hn : L.later m n) (hc' : ConfBoth L F n c' d')
    {o : Past mem} {k : Caches M} {κ : Cache M} (hk : CallsOK L mem P near ℓ o.made u m ((f, p) :: layerFns b) o.calls k.now) (hl : LeftOK L mem near ℓ o.made m k.left)
    (hq : leaves q = none) (hb : ∀ s body rest around v, p ≠ .inside (.stmts (.scope s body :: rest)) around v) (hr : ∀ r ∈ ℓ, ∀ t, mem.Has r.world' t → mem.Has u t) :
    CallsOK L mem P near ℓ (o.after P ⟨.function f p u, b⟩).made (c'.world mem) n (fns c') (o.after P ⟨.function f p u, b⟩).calls (k.after κ ⟨.function f q w, b'⟩).now ∧
      LeftOK L mem near ℓ (o.after P ⟨.function f p u, b⟩).made n (k.after κ ⟨.function f q w, b'⟩).left := by
  have has := fun r => step_has hF hs (r := r)
  cases hc with
  | function hp hw hu hbb =>
  have ht := turn_rel (both_agrees hL hF m u) hp
  obtain ⟨calls, made, kept⟩ := o
  obtain ⟨now, left⟩ := k
  simp only at hk hl
  cases hk with
  | @cons _ c uκ D _ cs κs hk hks =>
  obtain ⟨u₀, κ₀⟩ := uκ
  simp only [Past.after, Caches.after]
  rw [show (Tree.form M).turn (P f) p = turn p from rfl]
  generalize hx : turn p = x, hy : turn q = y at ht
  cases ht with
  | goes hp' =>
    rw [step_goes hx] at hs; cases hs
    have hc := hk.code.turn hx hb
    simp only [Cache.after, hq]
    exact ⟨.cons ((hk.place hc.1 hc.2.1).later hL (fun _ h => h) (fun _ _ h => h) has hn) (hks.later hL (fun _ h => h) (fun _ _ h => h) has hn),
      hl.later hL (fun _ h => h) (fun _ _ h => h) hn⟩
  | runs =>
    rw [step_runs hx] at hs; cases hs
    simp only [Cache.after, hq]
    exact ⟨.cons (hk.later hL (fun _ h => h) (fun _ _ h => h) has hn) (hks.later hL (fun _ h => h) (fun _ _ h => h) has hn), hl.later hL (fun _ h => h) (fun _ _ h => h) hn⟩
  | @ends e _ he =>
    rw [step_ends hx] at hs
    simp only
    have hm : ∀ h t, made h t → (made h t ∨ h = f ∧ mem.cell c.began t = none ∧ mem.cell u t ≠ none) := fun _ _ => .inl
    have hks := hks.later hL (ℓ' := ℓ) (fun _ h => h) hm has hn
    constructor
    · rcases goesBack_fns hs with h | ⟨f', p', rest, h, h'⟩
      · rw [h]; exact hks
      · rw [h] at hks; rw [h']
        cases hks with
        | cons h₁ h₂ => exact .cons (h₁.place (h₁.code.after e).1 (h₁.code.after e).2.1) h₂
    · intro f' v κ' hκ
      rcases hκ with hκ | ⟨rfl, rfl, rfl⟩
      · exact (hl.later hL (ℓ' := ℓ) (fun _ h => h) hm hn) f' v κ' hκ
      · obtain ⟨n', hn'⟩ := hk.began
        refine ⟨c.began, n', hn', fun i e he => ?_⟩
        obtain ⟨r, hr', h₁, h₂, h₃, h₄, h₅⟩ := hk.entries i e he
        refine ⟨r, hr', h₁.later hL hn, h₂, h₃, h₄, fun t ht => ?_⟩
        rcases h₅ with h₅ | ⟨_, h₅⟩
        · exact .inl (h₅ t ht)
        · refine .inr ⟨rfl, Classical.byContradiction fun h => ht.1 (h₅ t h), hr r hr' t ht.2⟩
  | stops => rw [step_stops hx] at hs; cases hs

end

end

end ReactCompiler.Blocks
