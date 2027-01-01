import ReactCompiler.Small.Runs

/-!
# Which rules a small program keeps

`explore` goes through all runs of a program and looks at each state whether the rules hold there. When it says yes, the program keeps them (`explore_says`).
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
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

/-! ## What one can get to -/

/-- All that one finds going on from these objects. -/
def found (w : World) : Nat → List Nat → List Nat
  | 0, rs => rs
  | n + 1, rs => found w n (rs ++ (rs.flatMap fun r => match w.store[r]? with | some xs => Holds.refs xs | none => []).filter (!rs.contains ·))

/-- There is no way out of these. -/
def shut (w : World) (rs : List Nat) : Bool := rs.all fun r => match w.store[r]? with
  | some xs => (Holds.refs xs).all rs.contains
  | none => true

/-- The objects that one can get to from these values. -/
def reached (w : World) (vs : List Value) : Option (List Nat) := match shut w (found w (w.store.length + 1) (Holds.refs vs)), (Holds.refs vs).all (found w (w.store.length + 1) (Holds.refs vs)).contains with
  | true, true => some (found w (w.store.length + 1) (Holds.refs vs))
  | _, _ => none

theorem reach_found {w : World} {vs : List Value} {rs : List Nat} (h : shut w rs = true) (hv : (Holds.refs vs).all rs.contains = true) {r : Nat} (hr : Reach mem w vs r) : r ∈ rs := by
  simp only [List.all_eq_true, List.contains_iff_mem] at hv
  refine hr (· ∈ rs) (fun t x ht hx => (only_iff (X := List Value)).2 fun u hu => ?_) fun v hv' => (only_iff (X := Value)).2 fun u hu => hv u (List.mem_flatMap.2 ⟨v, hv', hu⟩)
  have := List.all_eq_true.1 h t ht
  rw [show w.store[t]? = some x from hx] at this
  simp only [List.all_eq_true, List.contains_iff_mem] at this
  exact this u hu

theorem found_reach {w : World} {vs : List Value} : ∀ {n : Nat} {rs : List Nat}, (∀ r ∈ rs, Reach mem w vs r) → ∀ r ∈ found w n rs, Reach mem w vs r
  | 0, _, h => h
  | n + 1, rs, h => by
    refine found_reach (n := n) fun r hr => ?_
    rcases List.mem_append.1 hr with hr | hr
    · exact h r hr
    · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.1 (List.mem_filter.1 hr).1
      intro S hS hvs
      cases hx : w.store[t]? with
      | none => rw [hx] at hr; cases hr
      | some xs =>
        rw [hx] at hr
        exact (only_iff (X := List Value)).1 (hS t xs (h t ht S hS hvs) hx) r hr

theorem reached_iff {w : World} {vs : List Value} {rs : List Nat} (h : reached w vs = some rs) (r : Nat) : r ∈ rs ↔ Reach mem w vs r := by
  unfold reached at h
  split at h
  · next h₁ h₂ =>
    cases h
    refine ⟨found_reach (fun t ht S _ hvs => ?_) r, reach_found h₁ h₂⟩
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.1 ht
    exact (only_iff (X := Value)).1 (hvs v hv) t ht
  · cases h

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
  | some (p, vs, w) => match role n.fn p with
    | .hook => match dirty P fuel x with
      | some d => some { n with now := none, since := x.1.world mem, dirt := d }
      | none => none
    | .lends => match dirty P fuel x, reached w vs with
      | some d, some rs => some { n with now := none, since := x.1.world mem, dirt := d, own := n.own.filter (!rs.contains ·) }
      | _, _ => none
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
      | lends =>
        rw [hr] at hrole
        simp only [hr, hrole] at hn ⊢
        split at hn
        · next d rs hd hrs =>
          cases hn
          refine ⟨h.fn, fun r => ?_, rfl, fun r hr => clean_fixed ⟨fuel, x, d, rfl, hd, hr⟩, trivial⟩
          show _ ∧ _ ↔ _
          rw [List.mem_filter, h.own, hw]
          refine and_congr_right fun _ => ?_
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, reached_iff hrs]
        · cases hn
      | reads | computes | makes | finds | closes | captures | shows | stores | calls => rw [hr] at hrole; simp only [hr, hrole] at hn ⊢; exact rest hn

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

/-! ## The rules at a state -/

/-- Whether the instruction looks at no other objects than these. -/
def seen (g : Going) (ok : Nat → Bool) : Bool := match g.task with
  | .run (.get _) (.ref r :: _) | .run (.put _) (.ref r :: _) => ok r
  | .run .state _ => false
  | _ => true

theorem seen_sees {g : Going} {ok : Nat → Bool} {V : Nat → Prop} (h : seen g ok = true) (hok : ∀ r, ok r = true → V r) : foot.sees V g := by
  show Going.sees V g
  unfold seen at h
  unfold Going.sees
  generalize g.task = t at h
  cases t with
  | gives => trivial
  | run op vs => cases op with
    | get | put => cases vs with
      | nil => trivial
      | cons v vs => cases v <;> first | trivial | exact hok _ h
    | state => cases h
    | _ => trivial


/-- In both worlds React renders, and it's the same instance. -/
def near (u w : World) : Bool := u.rest.react.isSome && decide (u.rest.react = w.rest.react)

/-- React, when these functions are components. -/
@[reducible] def reacts (component : Nat → Bool) : React lang := ⟨component, fun u w => near u w = true⟩

section
variable (P) (role : Nat → Place → Role) (renders : Nat → Bool) (who : Num) (fuel : Nat)

/-- The instruction of a render that is running, if it calls no hook. -/
def SNote.working (n : SNote) : Option (Place × List Value × World) := match n.now with
  | some (p, vs, w) => if renders n.fn && !(role n.fn p).isHook then some (p, vs, w) else none
  | none => none

def keeps (x : SState) (ns : List SNote) (l : List (World × List Nat)) : Rule → Bool
  | .looks => match x.1.now with
    | .instr g => ns.all fun n => match n.working role renders with
      | some (_, _, w) => seen g fun r => (Nat.blt r n.since.store.length && !n.own.contains r && !n.dirt.contains r) || n.own.contains r || (news w (x.1.world mem)).contains r
      | none => true
    | _ => true
  | .quiet => ns.all fun n => match n.working role renders with
    | some (p, vs, w) => decide (role n.fn p = .calls) || (writes P x.1).all fun c => (changed (x.1.world mem) (c.world mem)).all fun r =>
        !Nat.blt r (x.1.world mem).store.length || (news w (x.1.world mem)).contains r || (decide (role n.fn p = .stores) && decide (vs.head? = some (.ref r)))
    | none => true
  | .reads => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (p, _, w) => !decide (role n.fn p = .reads) || match Going.step g with
        | .ends (.value v) _ => (Holds.refs v).all (Nat.blt · w.store.length)
        | _ => true
      | none => true
    | _, _ => true
  | .computes => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (p, _, _) => !decide (role n.fn p = .computes) || match Going.step g with
        | .ends (.value v) _ => (Holds.refs v).isEmpty
        | _ => true
      | none => true
    | _, _ => true
  | .makes => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (p, _, w) => !(decide (role n.fn p = .makes) || decide (role n.fn p = .closes) || decide (role n.fn p = .captures)) || match Going.step g with
        | .ends (.value v) w' => (Holds.refs v).all (news w w').contains
        | _ => true
      | none => true
    | _, _ => true
  | .closes => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (p, vs, _) => !(decide (role n.fn p = .closes) || decide (role n.fn p = .captures)) || match Going.step g with
        | .ends (.value v) w' => match reached w' [v] with
          | some rs => vs.all fun u => (Holds.refs u).all rs.contains
          | none => false
        | _ => true
      | none => true
    | _, _ => true
  | .given => match x.1.now, ns with
    | .function f p w, n :: _ => !renders f || match turn p with
      | .runs _ vs => !(decide (role f p = .shows) || decide (role f p = .hook)) || (writes P x.1).all fun c =>
        match reached w vs, dirty P fuel (c, x.2.after x.1) with
          | some rs, some d => n.own.all fun r => !rs.contains r || !d.contains r
          | _, _ => false
      | _ => true
    | _, _ => true
  | .elements => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (p, _, w) => !(decide (role n.fn p = .shows) || decide (role n.fn p = .closes)) || match Going.step g with
        | .ends _ w' => (writes P x.1).all fun c => match dirty P fuel (c, x.2.after x.1) with
          | some d => (news w w').all (!d.contains ·)
          | none => false
        | _ => true
      | none => true
    | _, _ => true
  | .ended => match x.1.now, ns with
    | .function f p _, n :: _ => !renders f || match turn p with
      | .ends _ => (writes P x.1).all fun c => match dirty P fuel (c, x.2.after x.1) with
        | some d => n.own.all (!d.contains ·)
        | none => false
      | _ => true
    | _, _ => true
  | .alone => match x.1.now with
    | .instr g => match Going.step g with
      | .calls f _ _ => ns.all fun n => (n.working role renders).isNone || !renders f
      | _ => true
    | _ => true
  | .asks => match x.1.now with
    | .instr g => match Going.step g with
      | .needs _ => ns.all fun n => (n.working role renders).isNone
      | _ => true
    | _ => true
  | .rest => match x.1.now, ns with
    | .instr g, n :: _ => match n.working role renders with
      | some (_, _, w) => match Going.step g with
        | .ends _ w' => decide (w'.rest = w.rest)
        | _ => true
      | none => true
    | _, _ => true
  | .meets => match x.1.now with
    | .function f _ w => !renders f || decide (w.rest.who = who)
    | _ => true
  | .called => l.all fun a => a.2.isEmpty || near a.1 a.1
  | .order => l.all fun a => l.all fun b => !near a.1 b.1 || a.2.isPrefixOf b.2 || b.2.isPrefixOf a.2

end

theorem is_working {role : Nat → Place → Role} {renders : Nat → Bool} {n : SNote} {m : Note mem (Tree.form lang)} (h : n.Is P m) (hr : renders m.fn = true) {p : Place} {vs : List Value}
    {y : State (F := Tree.form lang) mem} (hn : m.now = some (p, vs, y)) (hh : (role m.fn p).isHook = false) : n.working role renders = some (p, vs, y.1.world mem) := by
  have hnow := h.now
  unfold SNote.working
  cases hn' : n.now with
  | none => rw [hn', hn] at hnow; exact hnow.elim
  | some q =>
    obtain ⟨p', vs', w⟩ := q
    rw [hn', hn] at hnow
    obtain ⟨rfl, rfl, rfl⟩ := hnow
    rw [← h.fn]
    simp only [hr, hh, Bool.not_false, Bool.and_self, ite_true]

theorem pairs_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons h _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, h⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem next_real {x : SState} {c : Conf (Tree.form lang)} {o : Past mem} (hx : SState.real x = (c, o)) (c' : Conf (Tree.form lang)) :
    SState.real (c', x.2.after c) = (c', o.after P c) := by
  obtain ⟨d, q⟩ := x
  cases hx
  show (c', _) = (c', _)
  rw [real_after P]

/-- A rule that holds at each state of the runs of `g`. -/
theorem keeps_says {role : Nat → Place → Role} {component renders : Nat → Bool} {who : Num} {fuel : Nat} {g : Going} {r : Rule}
    (h : ∀ {X ms}, Told (mem := mem) P role g X ms → ∃ x ns l, SState.real x = X ∧ Pairs (SNote.Is P) ns ms ∧ keeps P role renders who fuel x ns l r = true)
    (h' : ∀ {X l}, Renders (mem := mem) P component renders g X l → ∃ x ns, keeps P role renders who fuel x ns l r = true) : r.Says P role foot renders (reacts component) g := by
  have mem_of {d : List Nat} {t : Nat} (h : (!d.contains t) = true) : t ∉ d := by simpa using h
  cases r with
  | looks =>
    intro X ms m p vs y g' hw hg
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    obtain ⟨n, hn, his⟩ := pairs_mem hp hw.note
    have hwk := is_working his hw.render hw.now hw.noHook
    have hg : x.1.now = .instr g' := hg
    simp only [keeps, hg] at hk
    have hk := List.all_eq_true.1 hk n hn
    rw [hwk] at hk
    refine seen_sees hk fun t ht => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem] at ht
    rcases ht with (ht | ht) | ht
    · refine .inl ⟨?_, fun ho => mem_of ht.1.2 ((his.own t).1 ho), his.fixed t (mem_of ht.2)⟩
      rw [his.since]; exact has_iff.2 ht.1.1
    · exact .inr (.inl ((his.own t).2 ht))
    · exact .inr (.inr (mem_news.1 ht))
  | quiet =>
    intro X ms m p vs y c hw hrole hs t ht hne
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    obtain ⟨n, hn, his⟩ := pairs_mem hp hw.note
    have hwk := is_working his hw.render hw.now hw.noHook
    have hk := List.all_eq_true.1 hk n hn
    rw [hwk] at hk
    rw [his.fn] at hrole ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, hrole, false_or] at hk
    have hk := List.all_eq_true.1 (List.all_eq_true.1 hk c (nexts_writes P hs)) t (mem_changed hne)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hk
    rcases hk with (hk | hk) | hk
    · exact absurd (Nat.blt_eq.mpr (has_iff.1 ht)) fun e => by have := hk.symm.trans e; cases this
    · exact .inl (mem_news.1 hk)
    · refine .inr ⟨hk.1, .ref t, hk.2, fun ho => ?_⟩
      exact (only_iff (X := Value)).1 ho t List.mem_cons_self rfl
  | reads =>
    intro X ms m p vs y g' v w hw hrole hg hs
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends (.value v) w := hs
      rw [his.fn] at hrole
      simp only [keeps, hg, hwk, hrole, hs, decide_true, Bool.not_true, Bool.false_or] at hk
      exact (only_iff (X := Value)).2 fun t ht => has_iff.2 (all_lt.1 hk t ht)
  | computes =>
    intro X ms m p vs y g' v w hw hrole hg hs
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends (.value v) w := hs
      rw [his.fn] at hrole
      simp only [keeps, hg, hwk, hrole, hs, decide_true, Bool.not_true, Bool.false_or, List.isEmpty_iff] at hk
      exact (only_iff (X := Value)).2 fun t ht => by rw [hk] at ht; cases ht
  | makes =>
    intro X ms m p vs y g' v w hw hrole hg hs
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends (.value v) w := hs
      rw [his.fn] at hrole
      simp only [keeps, hg, hwk, hs, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk
      have hk := hk.resolve_left fun h => hrole.elim h.1.1 (·.elim h.1.2 h.2)
      exact (only_iff (X := Value)).2 fun t ht => mem_news.1 (List.contains_iff_mem.1 (List.all_eq_true.1 hk t ht))
  | closes =>
    intro X ms m p vs y g' v w hw hrole hg hs u hu
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends (.value v) w := hs
      rw [his.fn] at hrole
      simp only [keeps, hg, hwk, hs, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk
      have hk := hk.resolve_left fun h => hrole.elim h.1 h.2
      split at hk
      · next rs hrs => exact (only_iff (X := Value)).2 fun t ht => (reached_iff hrs t).1 (List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 hk u hu) t ht))
      · cases hk
  | given =>
    intro f p w b o ms m op vs c hT hr ht hrole hs t ho hreach
    obtain ⟨x, ns, _, hx, hp, hk⟩ := h hT
    cases hp with
    | cons his =>
      have hc : x.1 = ⟨.function f p w, b⟩ := congrArg Prod.fst hx
      have hr : renders f = true := hr
      have ht : turn p = .runs op vs := ht
      simp only [keeps, hc, hr, ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk
      have hk := List.all_eq_true.1 (hk.resolve_left fun h => hrole.elim h.1 h.2) c (nexts_writes P hs)
      split at hk
      · next rs d hrs hd =>
        have hk := List.all_eq_true.1 hk t ((his.own t).1 ho)
        rcases Bool.or_eq_true_iff.1 hk with hk | hk
        · exact absurd ((reached_iff hrs t).2 hreach) (mem_of hk)
        · exact clean_fixed ⟨fuel, _, d, next_real hx c, hd, mem_of hk⟩
      · cases hk
  | elements =>
    intro X ms m p vs y g' e w c hw hrole hg hs hc _ t ht
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends e w := hs
      rw [his.fn] at hrole
      simp only [keeps, hg, hwk, hs, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk
      have hk := List.all_eq_true.1 (hk.resolve_left fun h => hrole.elim h.1 h.2) c (nexts_writes P hc)
      split at hk
      · next d hd =>
        refine clean_fixed ⟨fuel, (c, x.2.after x.1), d, ?_, hd, mem_of (List.all_eq_true.1 hk t (mem_news.2 ht))⟩
        show (c, _) = (c, _); rw [real_after P]; rfl
      · cases hk
  | ended =>
    intro f p w b o ms m e c hT hr ht hs t ho
    obtain ⟨x, ns, _, hx, hp, hk⟩ := h hT
    cases hp with
    | cons his =>
      have hc : x.1 = ⟨.function f p w, b⟩ := congrArg Prod.fst hx
      have hr : renders f = true := hr
      have ht : turn p = .ends e := ht
      simp only [keeps, hc, hr, ht, Bool.not_true, Bool.false_or] at hk
      have hk := List.all_eq_true.1 hk c (nexts_writes P hs)
      split at hk
      · next d hd => exact clean_fixed ⟨fuel, _, d, next_real hx c, hd, mem_of (List.all_eq_true.1 hk t ((his.own t).1 ho))⟩
      · cases hk
  | alone =>
    intro X ms m p vs y g' f us w hw hg hs hr
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    obtain ⟨n, hn, his⟩ := pairs_mem hp hw.note
    have hwk := is_working his hw.render hw.now hw.noHook
    have hg : x.1.now = .instr g' := hg
    have hs : Going.step g' = .calls f us w := hs
    simp only [keeps, hg, hs] at hk
    have hk := List.all_eq_true.1 hk n hn
    have hr : renders f = true := hr
    simp only [hwk, hr, Option.isNone_some, Bool.not_true, Bool.or_self] at hk
    cases hk
  | asks =>
    intro X ms m p vs y g' k hw hg hs
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    obtain ⟨n, hn, his⟩ := pairs_mem hp hw.note
    have hwk := is_working his hw.render hw.now hw.noHook
    have hg : x.1.now = .instr g' := hg
    have hs : Going.step g' = .needs k := hs
    simp only [keeps, hg, hs] at hk
    have hk := List.all_eq_true.1 hk n hn
    rw [hwk] at hk; cases hk
  | rest =>
    intro X ms m p vs y g' e w hw hg hs
    obtain ⟨x, ns, _, rfl, hp, hk⟩ := h hw.told
    cases hp with
    | cons his =>
      have hwk := is_working his hw.render hw.now hw.noHook
      have hg : x.1.now = .instr g' := hg
      have hs : Going.step g' = .ends e w := hs
      simp only [keeps, hg, hwk, hs, decide_eq_true_eq] at hk
      exact hk
  | meets =>
    intro f p p' w w' b b' o o' hA hB hr
    have told {Y} (h : After P (⟨.instr g, []⟩, .none mem) Y) : ∃ ms, Told (mem := mem) P role g Y ms := by
      induction h with
      | here => exact ⟨_, .start⟩
      | more _ hs ih =>
        obtain ⟨ms, ih⟩ := ih
        cases hs with
        | writes hs hk => exact ⟨_, .writes ih hs hk⟩
        | reuses hc hr => exact ⟨_, .reuses ih hc hr⟩
    have hr : renders f = true := hr
    have one {p w b o} (h' : After P (⟨.instr g, []⟩, .none mem) (⟨.function f p w, b⟩, o)) : (World.rest w).who = who := by
      obtain ⟨ms, hT⟩ := told h'
      obtain ⟨x, ns, _, hx, _, hk⟩ := h hT
      have hc : x.1 = ⟨.function f p w, b⟩ := congrArg Prod.fst hx
      simp only [keeps, hc, hr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk
      exact hk
    exact (one (hA.trans hB)).trans (one hA).symm
  | called =>
    intro X l hl a ha hne
    obtain ⟨_, _, hk⟩ := h' hl
    have hk := List.all_eq_true.1 hk a ha
    simp only [Bool.or_eq_true, List.isEmpty_iff] at hk
    exact hk.resolve_left hne
  | order =>
    intro X l hl a ha b hb hn
    obtain ⟨_, _, hk⟩ := h' hl
    have hk := List.all_eq_true.1 (List.all_eq_true.1 hk a ha) b hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isPrefixOf_iff_prefix] at hk
    rcases hk with (hk | hk) | hk
    · exact absurd (hk.symm.trans hn) nofun
    · exact .inl hk
    · exact .inr hk

/-! ## All states -/

section
variable (P) (role : Nat → Place → Role) (component renders : Nat → Bool) (who : Num) (fuel : Nat) (rules : List Rule)

/-- All runs from here come to an end after at most so many steps, and these rules hold all the way. -/
def explore : Nat → SState → List SNote → List (World × List Nat) → Bool
  | 0, _, _, _ => false
  | n + 1, x, ns, l =>
    rules.all (keeps P role renders who fuel x ns l) &&
    ((writes P x.1).filter (leaves x.2 x.1)).all (fun c => match snotes P role fuel x (c, x.2.after x.1) ns with
      | some ns' => explore n (c, x.2.after x.1) ns' (rendered component renders x.1 l)
      | none => false) &&
    (reuses x).all fun x' => explore n x' ns l

/-- The state that a run of `g` begins in. -/
def begin_ (g : Going) : SState := (⟨.instr g, []⟩, {})

end

section
variable {role : Nat → Place → Role} {component renders : Nat → Bool} {who : Num} {fuel n : Nat} {rules : List Rule}

theorem begin_real (g : Going) : SState.real (begin_ g) = (⟨.instr g, []⟩, .none mem) := by
  show (_, SPast.real {}) = (_, _)
  unfold SPast.real
  congr 2
  · funext _ _; exact propext ⟨fun h => (by cases h), fun h => h.elim⟩
  · funext _; exact propext ⟨fun h => (by cases h), fun h => h.elim⟩

theorem explore_rule {x : SState} {ns : List SNote} {l : List (World × List Nat)} (h : explore P role component renders who fuel rules n x ns l = true) {r : Rule} (hr : r ∈ rules) :
    keeps P role renders who fuel x ns l r = true := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold explore at h
    simp only [Bool.and_eq_true] at h
    exact List.all_eq_true.1 h.1.1 r hr

theorem explore_writes {x : SState} {ns : List SNote} {l : List (World × List Nat)} (h : explore P role component renders who fuel rules n x ns l = true) {c : Conf (Tree.form lang)}
    (hs : Writes P x.1 c) (hk : x.2.real.Leaves x.1 c) :
    ∃ n' ns', snotes P role fuel x (c, x.2.after x.1) ns = some ns' ∧ explore P role component renders who fuel rules n' (c, x.2.after x.1) ns' (rendered component renders x.1 l) = true := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold explore at h
    simp only [Bool.and_eq_true] at h
    have h := List.all_eq_true.1 h.1.2 c (List.mem_filter.2 ⟨nexts_writes P hs, leaves_iff.2 hk⟩)
    split at h
    · next ns' hn => exact ⟨n, ns', hn, h⟩
    · cases h

theorem explore_reuses {x x' : SState} {ns : List SNote} {l : List (World × List Nat)} (h : explore P role component renders who fuel rules n x ns l = true) (hx : x' ∈ reuses x) :
    ∃ n', explore P role component renders who fuel rules n' x' ns l = true := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold explore at h
    simp only [Bool.and_eq_true] at h
    exact ⟨n, List.all_eq_true.1 h.2 x' hx⟩

theorem after_real (x : SState) (c : Conf (Tree.form lang)) : SState.real (c, x.2.after x.1) = (c, x.2.real.after P x.1) := by show (c, _) = (c, _); rw [real_after P]

/-- A program whose runs are all explored keeps the rules that were looked at. -/
theorem explore_says {g : Going} (h : explore P role component renders who fuel rules n (begin_ g) [] [] = true) {r : Rule} (hr : r ∈ rules) :
    r.Says P role foot renders (reacts component) g := by
  refine keeps_says (who := who) (fuel := fuel) (fun {X ms} hT => ?_) fun {X l} hl => ?_
  · have : ∃ n x ns l, SState.real x = X ∧ Pairs (SNote.Is P) ns ms ∧ explore P role component renders who fuel rules n x ns l = true := by
      induction hT with
      | start => exact ⟨n, begin_ g, [], [], begin_real g, .nil, h⟩
      | writes _ hs hk ih =>
        obtain ⟨n, x, ns, l, hx, hp, he⟩ := ih
        cases hx
        obtain ⟨n', ns', hn, he⟩ := explore_writes he hs hk
        refine ⟨n', _, ns', _, after_real (P := P) x _, ?_, he⟩
        have := notes_is hp hn
        rw [after_real (P := P)] at this
        exact this
      | reuses _ hc hr' ih =>
        obtain ⟨n, ⟨c, o⟩, ns, l, hx, hp, he⟩ := ih
        cases hx
        rcases nexts_reuses hc hr' with h' | ⟨x', hx', h'⟩
        · exact ⟨n, _, ns, l, h'.symm, hp, he⟩
        · obtain ⟨n', he⟩ := explore_reuses he hx'
          exact ⟨n', x', ns, l, h', hp, he⟩
    obtain ⟨n, x, ns, l, hx, hp, he⟩ := this
    exact ⟨x, ns, l, hx, hp, explore_rule he hr⟩
  · have : ∃ n x ns, SState.real x = X ∧ explore P role component renders who fuel rules n x ns l = true := by
      induction hl with
      | start => exact ⟨n, begin_ g, [], begin_real g, h⟩
      | writes _ hs hk ih =>
        obtain ⟨n, x, ns, hx, he⟩ := ih
        cases hx
        obtain ⟨n', ns', _, he⟩ := explore_writes he hs hk
        exact ⟨n', _, ns', after_real (P := P) x _, he⟩
      | reuses _ hc hr' ih =>
        obtain ⟨n, ⟨c, o⟩, ns, hx, he⟩ := ih
        cases hx
        rcases nexts_reuses hc hr' with h' | ⟨x', hx', h'⟩
        · exact ⟨n, _, ns, h'.symm, he⟩
        · obtain ⟨n', he⟩ := explore_reuses he hx'
          exact ⟨n', x', ns, h', he⟩
    obtain ⟨n, x, ns, _, he⟩ := this
    exact ⟨x, ns, explore_rule he hr⟩

end

end ReactCompiler.Small
