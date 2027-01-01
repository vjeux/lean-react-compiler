import ReactCompiler.Small.Runs

/-!
# Which rules a small program keeps

`explore` goes through all runs of a program and looks at each state whether the rules hold there. When it says yes, the program keeps them (`explore_says`).
-/

namespace ReactCompiler.Small

open Code Tree Rules Blocks

variable (P : Prog)

theorem nexts {x : SState} {y : State (F := Tree.form lang) mem} (h : Step P x.real y) :
    y = x.real ∨ (∃ c ∈ writes P x.1, leaves x.2 x.1 c = true ∧ Writes P x.1 c ∧ y = SState.real (c, x.2.after x.1)) ∨ ∃ x' ∈ reuses x, x'.real = y := by
  obtain ⟨c, o⟩ := x
  generalize hX : SState.real (c, o) = X at h
  cases h with
  | @writes _ _ c' hw hk =>
    cases hX
    exact .inr (.inl ⟨c', nexts_writes P hw, leaves_iff.2 hk, hw, by show (c', _) = (c', _); rw [real_after P]⟩)
  | @reuses f p w w' below o' call calls s hc hr =>
    cases hX
    rcases nexts_reuses hc hr with h | h
    · exact .inl h
    · exact .inr (.inr h)

/-! ## Objects that are changed some day -/

def changed (u w : World) : List Nat := (List.range (max u.store.length w.store.length)).filter fun r => !decide (w.store[r]? = u.store[r]?)

theorem mem_changed {u w : World} {r : Nat} (h : mem.cell w r ≠ mem.cell u r) : r ∈ changed u w := by
  refine List.mem_filter.2 ⟨List.mem_range.2 (Classical.byContradiction fun hn => h ?_), ?_⟩
  · have hn := Nat.not_lt.1 hn
    show w.store[r]? = u.store[r]?
    rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_max_right _ _) hn), List.getElem?_eq_none (Nat.le_trans (Nat.le_max_left _ _) hn)]
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h

def gather (k : SState → Option (List Nat)) : List SState → List Nat → Option (List Nat)
  | [], acc => some acc
  | x :: xs, acc => match k x with
    | some d => gather k xs (d ++ acc)
    | none => none

theorem gather_some {k : SState → Option (List Nat)} : ∀ {xs : List SState} {acc d : List Nat}, gather k xs acc = some d → (∀ r ∈ acc, r ∈ d) ∧ ∀ x ∈ xs, ∃ d', k x = some d' ∧ ∀ r ∈ d', r ∈ d
  | [], _, _, h => by cases h; exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | x :: xs, acc, d, h => by
    unfold gather at h
    split at h
    · next d' hd =>
      obtain ⟨h₁, h₂⟩ := gather_some h
      refine ⟨fun r hr => h₁ r (List.mem_append_right _ hr), fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨d', hd, fun r hr => h₁ r (List.mem_append_left _ hr)⟩
      · exact h₂ y hy
    · cases h

/-- All states that can come next. -/
def after_ (x : SState) : List SState := ((writes P x.1).filter (leaves x.2 x.1)).map (fun c => (c, x.2.after x.1)) ++ reuses x

/-- The objects that are changed or made from here on. -/
def dirty : Nat → SState → Option (List Nat)
  | 0, _ => none
  | n + 1, x => gather (dirty n) (after_ P x) ((writes P x.1).flatMap fun c => changed (x.1.world mem) (c.world mem))

def Clean (r : Nat) (X : State (F := Tree.form lang) mem) : Prop := ∃ n x d, SState.real x = X ∧ dirty P n x = some d ∧ r ∉ d

variable {P}

theorem clean_step {r : Nat} {X Y : State (F := Tree.form lang) mem} (h : Clean P r X) (hs : Step P X Y) : Clean P r Y := by
  obtain ⟨n, x, d, rfl, hd, hr⟩ := h
  rcases nexts P hs with rfl | ⟨c, hc, hl, _, rfl⟩ | ⟨x', hx, rfl⟩
  · exact ⟨n, x, d, rfl, hd, hr⟩
  all_goals cases n with
    | zero => cases hd
    | succ n => _
  · obtain ⟨d', h₁, h₂⟩ := (gather_some hd).2 (c, x.2.after x.1) (List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, hl⟩, rfl⟩))
    exact ⟨n, _, d', rfl, h₁, fun h => hr (h₂ r h)⟩
  · obtain ⟨d', h₁, h₂⟩ := (gather_some hd).2 x' (List.mem_append_right _ hx)
    exact ⟨n, x', d', rfl, h₁, fun h => hr (h₂ r h)⟩

theorem clean_fixed {r : Nat} {X : State (F := Tree.form lang) mem} (h : Clean P r X) : Fixed P X r := by
  intro Y hY c hc
  have hY : Clean P r Y := by
    clear hc
    induction hY with
    | here => exact h
    | more _ hs ih => exact clean_step ih hs
  obtain ⟨n, x, d, rfl, hd, hr⟩ := hY
  cases n with
  | zero => cases hd
  | succ n =>
    refine Classical.byContradiction fun hne => hr ((gather_some hd).1 r ?_)
    exact List.mem_flatMap.2 ⟨c, nexts_writes P hc, mem_changed hne⟩

/-! ## What is remembered of the calls -/

structure SNote where
  fn : Nat
  own : List Nat
  /-- The world when the call began or its last hook ended, and the objects that were changed from then on. -/
  since : World
  dirt : List Nat
  now : Option (Place × List Value × World)

/-- The two say the same. -/
structure SNote.Is (P : Prog) (n : SNote) (m : Note mem (Tree.form lang)) : Prop where
  fn : m.fn = n.fn
  own : ∀ r : Nat, m.own r ↔ r ∈ n.own
  since : m.since.1.world mem = n.since
  fixed : ∀ r : Nat, r ∉ n.dirt → Fixed P m.since r
  now : match n.now, m.now with
    | none, none => True
    | some (p, vs, w), some (p', vs', y) => p' = p ∧ vs' = vs ∧ y.1.world mem = w
    | _, _ => False

section
variable (P) (role : Nat → Place → Role) (fuel : Nat)

def SNote.done (n : SNote) (x : SState) : Option SNote := match n.now with
  | none => some n
  | some (p, _, w) => match role n.fn p with
    | .hook => match dirty P fuel x with
      | some d => some { n with now := none, since := x.1.world mem, dirt := d }
      | none => none
    | .lends => none
    | _ => some { n with now := none, own := n.own ++ news w (x.1.world mem) }

def snotes (x x' : SState) (ns : List SNote) : Option (List SNote) := match x.1.now with
  | .function _ p w => match ns with
    | n :: ns => match turn p with
      | .runs _ vs => some ({ n with now := some (p, vs, w) } :: ns)
      | .ends _ => some ns
      | _ => some (n :: ns)
    | [] => some []
  | .instr g => match Going.step g with
    | .calls f _ _ => match dirty P fuel x' with
      | some d => some (⟨f, [], x'.1.world mem, d, none⟩ :: ns)
      | none => none
    | .ends _ _ => match x.1.below with
      | .function _ _ :: _ => match ns with
        | n :: ns => match n.done P role fuel x' with
          | some n => some (n :: ns)
          | none => none
        | [] => some []
      | _ => some ns
    | _ => some ns

end

theorem done_is {role : Nat → Place → Role} {fuel : Nat} {n n' : SNote} {m : Note mem (Tree.form lang)} (h : n.Is P m) {x : SState} (hn : n.done P role fuel x = some n') :
    n'.Is P (m.done role x.real) := by
  have hnow := h.now
  unfold SNote.done at hn
  unfold Note.done
  cases hm : m.now with
  | none =>
    cases hn' : n.now with
    | none => rw [hn'] at hn; cases hn; exact h
    | some => rw [hn', hm] at hnow; exact hnow.elim
  | some q =>
    obtain ⟨p, vs, y⟩ := q
    cases hn' : n.now with
    | none => rw [hn', hm] at hnow; exact hnow.elim
    | some q' =>
      obtain ⟨p', vs', w⟩ := q'
      rw [hn', hm] at hnow
      obtain ⟨rfl, rfl, hw⟩ := hnow
      rw [hn'] at hn
      simp only at hn ⊢
      have hrole : role m.fn p = role n.fn p := by rw [h.fn]
      have rest {n'' : SNote} (he : some { n with now := none, own := n.own ++ news w (x.1.world mem) } = some n'') :
          n''.Is P { m with now := none, own := with_ mem m.own (y.1.world mem) (x.1.world mem) } := by
        cases he
        refine ⟨h.fn, fun r => ?_, h.since, h.fixed, trivial⟩
        show _ ∨ _ ↔ _
        rw [List.mem_append, h.own, hw, mem_news]
      cases hr : role n.fn p with
      | hook =>
        rw [hr] at hrole
        simp only [hr, hrole] at hn ⊢
        split at hn
        · next d hd =>
          cases hn
          exact ⟨h.fn, h.own, rfl, fun r hr => clean_fixed ⟨fuel, x, d, rfl, hd, hr⟩, trivial⟩
        · cases hn
      | lends => simp only [hr] at hn; cases hn
      | reads | makes | closes | shows | stores | calls => rw [hr] at hrole; simp only [hr, hrole] at hn ⊢; exact rest hn

/-- What is remembered goes on in the same way. -/
theorem notes_is {role : Nat → Place → Role} {fuel : Nat} {x x' : SState} {ns ns' : List SNote} {ms : List (Note mem (Tree.form lang))} (h : Pairs (SNote.Is P) ns ms)
    (hn : snotes P role fuel x x' ns = some ns') : Pairs (SNote.Is P) ns' (notes P role x.real x'.real ms) := by
  obtain ⟨⟨now, b⟩, o⟩ := x
  unfold snotes at hn
  cases now with
  | function f p w =>
    cases h with
    | nil => cases hn; exact .nil
    | @cons n m ns ms h hs =>
      simp only [SState.real, Rules.notes] at hn ⊢
      cases hp : turn p with
      | runs op vs =>
        have hp' : (form lang).turn (P f) p = .runs op vs := hp
        rw [hp] at hn; cases hn
        simp only [hp']
        exact .cons ⟨h.fn, h.own, h.since, h.fixed, rfl, rfl, rfl⟩ hs
      | ends e =>
        have hp' : (form lang).turn (P f) p = .ends e := hp
        rw [hp] at hn; cases hn
        simp only [hp']
        exact hs
      | goes q =>
        have hp' : (form lang).turn (P f) p = .goes q := hp
        rw [hp] at hn; cases hn
        simp only [hp']
        exact .cons h hs
      | stops =>
        have hp' : (form lang).turn (P f) p = .stops := hp
        rw [hp] at hn; cases hn
        simp only [hp']
        exact .cons h hs
  | instr g =>
    simp only [SState.real, Rules.notes] at hn ⊢
    cases hg : Going.step g with
    | calls f vs w =>
      have hg' : lang.step g = .calls f vs w := hg
      rw [hg] at hn
      simp only [hg'] at hn ⊢
      split at hn
      · next d hd =>
        cases hn
        exact .cons ⟨rfl, fun r => ⟨fun h => h.elim, fun h => by cases h⟩, rfl, fun r hr => clean_fixed ⟨fuel, x', d, rfl, hd, hr⟩, trivial⟩ h
      · cases hn
    | ends e w =>
      have hg' : lang.step g = .ends e w := hg
      rw [hg] at hn
      simp only [hg'] at hn ⊢
      cases b with
      | nil => cases hn; exact h
      | cons l b => cases l with
        | instr => cases hn; exact h
        | function f p =>
          cases h with
          | nil => cases hn; exact .nil
          | cons h hs =>
            simp only at hn ⊢
            split at hn
            · next n' hd => cases hn; exact .cons (done_is h hd) hs
            · cases hn
    | next g' =>
      have hg' : lang.step g = .next g' := hg
      rw [hg] at hn; simp only [hg'] at hn ⊢; cases hn; exact h
    | needs k =>
      have hg' : lang.step g = .needs k := hg
      rw [hg] at hn; simp only [hg'] at hn ⊢; cases hn; exact h
    | stops =>
      have hg' : lang.step g = .stops := hg
      rw [hg] at hn; simp only [hg'] at hn ⊢; cases hn; exact h

end ReactCompiler.Small
