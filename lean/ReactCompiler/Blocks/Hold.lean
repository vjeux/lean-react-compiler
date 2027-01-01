import ReactCompiler.Blocks.Turns
import ReactCompiler.Blocks.Again
import ReactCompiler.Blocks.Invariant

/-!
# What a part of a run can get to

While an instruction runs, and all that it calls, it has only the objects that it was given, those that one gets to from them, and new ones (`holds_step`). Others stay as they are.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

/-- A value that has only these objects, and itself. -/
def Has1 (mem : Memory M) (S : mem.Ref → Prop) (a b : M.Value) : Prop := a = b ∧ Only mem.onValue S a

/-- What a function reads from here on has only these objects. -/
def HoldsAt (mem : Memory M) (S : mem.Ref → Prop) (p : At M) : Prop := AtRel (Has1 mem S) p p

def HoldsLayer (mem : Memory M) (S : mem.Ref → Prop) : Layer (Tree.form M) → Prop
  | .function _ p => HoldsAt mem S p
  | .instr g => Only mem.onWaiting S g

def HoldsNow (F : Footing mem) (S : mem.Ref → Prop) : Now (Tree.form M) → Prop
  | .function _ p _ => HoldsAt mem S p
  | .instr g => F.holds S g

theorem has1_pairs {S : mem.Ref → Prop} {vs ws : List M.Value} : Pairs (Has1 mem S) vs ws ↔ vs = ws ∧ ∀ v ∈ vs, Only mem.onValue S v := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons h _ ih =>
      refine ⟨by rw [h.1, ih.1], fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h.2
      · exact ih.2 v hv
  · rintro ⟨rfl, h⟩
    induction vs with
    | nil => exact .nil
    | cons v vs ih => exact .cons ⟨rfl, h v List.mem_cons_self⟩ (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem has1_end {S : mem.Ref → Prop} {e d : End M.Value} (h : e = d ∧ Only mem.onValue S e.val) : End.Alike (Has1 mem S) e d := by
  obtain ⟨rfl, h⟩ := h
  cases e with
  | value => exact .value ⟨rfl, h⟩
  | thrown => exact .thrown ⟨rfl, h⟩

theorem has1_end' {S : mem.Ref → Prop} {e d : End M.Value} (h : End.Alike (Has1 mem S) e d) : e = d ∧ Only mem.onValue S e.val := by
  cases h with
  | value h => exact ⟨by rw [h.1], h.2⟩
  | thrown h => exact ⟨by rw [h.1], h.2⟩

section
variable (hF : F.Lawful)
include hF

theorem has1_agrees (S : mem.Ref → Prop) : Agrees (Has1 mem S) where
  answer a h := by rw [(has1_pairs.1 h).1]
  undefined := ⟨rfl, hF.undefined_only S⟩
  parts h := has1_pairs.2 ⟨by rw [h.1], hF.parts_only h.2⟩

omit hF in
theorem HoldsAt.mono {S S' : mem.Ref → Prop} (hs : ∀ r, S r → S' r) {p : At M} (h : HoldsAt mem S p) : HoldsAt mem S' p := AtRel.mono (fun _ _ h => ⟨h.1, h.2.mono hs⟩) h

omit hF in
theorem HoldsLayer.mono {S S' : mem.Ref → Prop} (hs : ∀ r, S r → S' r) {l : Layer (Tree.form M)} (h : HoldsLayer mem S l) : HoldsLayer mem S' l := by
  cases l with
  | function => exact HoldsAt.mono hs h
  | instr => exact Only.mono h hs

omit hF in
theorem stays_refl {S : mem.Ref → Prop} {w : M.World} (h : mem.Closed S w) : mem.Stays S w w :=
  have : with_ mem S w w = S := funext fun r => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩
  ⟨by rw [this]; exact h, fun _ _ _ => rfl⟩

omit hF in
theorem with_refl (S : mem.Ref → Prop) (w : M.World) : with_ mem S w w = S := funext fun r => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩

/-- A function goes on with a value. -/
theorem goesBack_holds {S : mem.Ref → Prop} {w : M.World} {e : End M.Value} {l : Layer (Tree.form M)} {b : List (Layer (Tree.form M))} (hl : HoldsLayer mem S l)
    (he : Only mem.onValue S e.val) (hw : mem.Closed S w) : ∃ now, goesBack P e w (l :: b) = .next ⟨now, b⟩ ∧ HoldsNow F S now ∧ (⟨now, b⟩ : Conf (Tree.form M)).world mem = w := by
  cases l with
  | function f p => exact ⟨_, rfl, after_rel (has1_agrees hF S) hl (has1_end ⟨rfl, he⟩), rfl⟩
  | instr g => exact ⟨_, rfl, hF.back_holds hl hw he, hF.world_back _ _ _⟩

/-- One step of a run whose upper part has only these objects: either that part goes on, or it has ended, and `rest` goes on with what it gave. -/
theorem holds_step {S : mem.Ref → Prop} {now : Now (Tree.form M)} {above rest : List (Layer (Tree.form M))} (hn : HoldsNow F S now) (ha : ∀ l ∈ above, HoldsLayer mem S l)
    (hw : mem.Closed S ((⟨now, above ++ rest⟩ : Conf (Tree.form M)).world mem)) {c' : Conf (Tree.form M)} (hs : Writes P ⟨now, above ++ rest⟩ c') :
    let w := (⟨now, above ++ rest⟩ : Conf (Tree.form M)).world mem
    (∃ now' above', c' = ⟨now', above' ++ rest⟩ ∧ HoldsNow F (with_ mem S w (c'.world mem)) now' ∧ (∀ l ∈ above', HoldsLayer mem (with_ mem S w (c'.world mem)) l) ∧
        mem.Stays S w (c'.world mem)) ∨
      above = [] ∧ ∃ e w', goesBack P e w' rest = .next c' ∧ Only mem.onValue (with_ mem S w w') e.val ∧ mem.Stays S w w' ∧
        ((∃ g, now = .instr g ∧ M.step g = .ends e w') ∨ ∃ f p, now = .function f p w' ∧ turn p = .ends e) := by
  intro w
  have more {w' : M.World} (l) (hl : l ∈ above) : HoldsLayer mem (with_ mem S w w') l := HoldsLayer.mono (fun _ h => .inl h) (ha l hl)
  -- something has ended
  have back {e : End M.Value} {w' : M.World} (hs : goesBack P e w' (above ++ rest) = .next c') (he : Only mem.onValue (with_ mem S w w') e.val) (hst : mem.Stays S w w')
      (hwhy : (∃ g, now = .instr g ∧ M.step g = .ends e w') ∨ ∃ f p, now = .function f p w' ∧ turn p = .ends e) :
      (∃ now' above', c' = ⟨now', above' ++ rest⟩ ∧ HoldsNow F (with_ mem S w (c'.world mem)) now' ∧ (∀ l ∈ above', HoldsLayer mem (with_ mem S w (c'.world mem)) l) ∧
        mem.Stays S w (c'.world mem)) ∨ above = [] ∧ ∃ e w', goesBack P e w' rest = .next c' ∧ Only mem.onValue (with_ mem S w w') e.val ∧ mem.Stays S w w' ∧
          ((∃ g, now = .instr g ∧ M.step g = .ends e w') ∨ ∃ f p, now = .function f p w' ∧ turn p = .ends e) := by
    cases above with
    | nil => exact .inr ⟨rfl, e, w', hs, he, hst, hwhy⟩
    | cons l above =>
      obtain ⟨now', h₁, h₂, h₃⟩ := goesBack_holds (P := P) (b := above ++ rest) hF (more (w' := w') l List.mem_cons_self) he hst.closed
      rw [List.cons_append, h₁] at hs
      cases hs
      exact .inl ⟨now', above, rfl, by rw [h₃]; exact h₂, by rw [h₃]; exact fun l' hl' => more l' (List.mem_cons_of_mem _ hl'), by rw [h₃]; exact hst⟩
  cases now with
  | function f p u =>
    have hu : w = u := rfl
    have hst : mem.Stays S w u := stays_refl hw
    have ht := turn_rel (has1_agrees hF S) hn
    rcases hs with hs | ⟨g, k, x, hs, _⟩
    · cases hx : turn p with
      | goes q =>
        rw [hx] at ht
        rw [step_goes hx] at hs; cases hs
        cases ht with
        | goes hq => exact .inl ⟨_, above, rfl, HoldsAt.mono (fun _ h => .inl h) hq, fun l hl => more l hl, hst⟩
      | runs op vs =>
        rw [hx] at ht
        rw [step_runs hx] at hs; cases hs
        cases ht with
        | runs hvs =>
          have hwo : (⟨.instr (M.start op vs u), .function f p :: (above ++ rest)⟩ : Conf (Tree.form M)).world mem = u := hF.world_start _ _ _
          refine .inl ⟨_, .function f p :: above, rfl, ?_, ?_, by rw [hwo]; exact hst⟩
          · rw [hwo]; exact hF.holds_more (fun _ h => .inl h) (hF.start_holds op hw (has1_pairs.1 hvs).2)
          · intro l hl
            rcases List.mem_cons.1 hl with rfl | hl
            · exact HoldsAt.mono (fun _ h => .inl h) hn
            · exact more l hl
      | ends e =>
        rw [hx] at ht
        rw [step_ends hx] at hs
        cases ht with
        | ends he => exact back hs (Only.mono (has1_end' he).2 fun _ h => .inl h) hst (.inr ⟨f, p, rfl, hx⟩)
      | stops => rw [step_stops hx] at hs; cases hs
    · cases hx : turn p with
      | goes => rw [step_goes hx] at hs; cases hs
      | runs => rw [step_runs hx] at hs; cases hs
      | ends => rw [step_ends hx] at hs; unfold goesBack at hs; split at hs <;> cases hs
      | stops => rw [step_stops hx] at hs; cases hs
  | instr g =>
    rcases hs with hs | ⟨g', k, x, hs, hk⟩
    · simp only [step] at hs
      cases hx : M.step g with
      | next g' =>
        rw [hx] at hs; cases hs
        obtain ⟨h₁, h₂⟩ := hF.next_holds hn hw hx
        exact .inl ⟨_, above, rfl, h₁, fun l hl => more l hl, h₂⟩
      | needs => rw [hx] at hs; cases hs
      | calls f vs u =>
        rw [hx] at hs; cases hs
        obtain ⟨h₁, h₂, h₃⟩ := hF.calls_holds hn hw hx
        refine .inl ⟨_, .instr g :: above, rfl, ?_, fun l hl => ?_, h₃⟩
        · exact .stmts (VarsRel.setAll _ (fun _ _ => .none) (has1_pairs.2 ⟨rfl, h₁⟩))
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact h₂
          · exact more l hl
      | ends e u =>
        rw [hx] at hs
        obtain ⟨h₁, h₂⟩ := hF.ends_holds hn hw hx
        exact back hs h₁ h₂ (.inl ⟨g, rfl, hx⟩)
      | stops => rw [hx] at hs; cases hs
    · simp only [step] at hs
      cases hx : M.step g with
      | needs l =>
        rw [hx] at hs; cases hs
        obtain ⟨g'', hl, rfl⟩ := Option.map_eq_some_iff.1 hk
        obtain ⟨h₁, h₂⟩ := hF.needs_holds hn hw hx hl
        exact .inl ⟨_, above, rfl, h₁, fun l hl => more l hl, h₂⟩
      | next => rw [hx] at hs; cases hs
      | calls => rw [hx] at hs; cases hs
      | ends => rw [hx] at hs; simp only at hs; unfold goesBack at hs; split at hs <;> cases hs
      | stops => rw [hx] at hs; cases hs

end

end ReactCompiler.Blocks
