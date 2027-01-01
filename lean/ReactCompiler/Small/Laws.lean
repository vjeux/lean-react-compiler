import ReactCompiler.Small.Language

/-!
# The laws of the small language

What the theorems about the blocks ask of a language holds of this one: `footing_lawful`, `likeness_lawful` and `sweeps`.
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
open Code

/-! ## Objects that are there -/

theorem all_lt {xs : List Nat} {n : Nat} : xs.all (Nat.blt · n) = true ↔ ∀ x ∈ xs, x < n := by simp only [List.all_eq_true, Nat.blt_eq]

theorem raw_whole {w : Raw} : w.whole = true ↔ (∀ (r : Nat) (xs : List Value), w.store[r]? = some xs → ∀ t ∈ Holds.refs xs, t < w.store.length) ∧ ∀ t ∈ Holds.refs w.rest, t < w.store.length := by
  unfold Raw.whole
  rw [Bool.and_eq_true, all_lt, List.all_eq_true]
  refine and_congr_left fun _ => ⟨fun h r xs hx => all_lt.1 (h xs (List.mem_of_getElem? hx)), fun h xs hx => all_lt.2 ?_⟩
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hx
  exact h r xs hr

theorem World.cells (w : World) {r : Nat} {xs : List Value} (h : w.store[r]? = some xs) : ∀ t ∈ Holds.refs xs, t < w.store.length := (raw_whole.1 w.2).1 r xs h
theorem World.kept (w : World) : ∀ t ∈ Holds.refs w.rest, t < w.store.length := (raw_whole.1 w.2).2

theorem going_whole {g : Going} : g.whole = true ↔ ∀ t ∈ Holds.refs g.task, t < g.world.store.length := all_lt

theorem has_iff {w : World} {r : Nat} : mem.Has w r ↔ r < w.store.length := by
  show w.store[r]? ≠ none ↔ _
  rw [ne_eq, List.getElem?_eq_none_iff, Nat.not_le]

theorem has_cell {w : World} {r : Nat} (h : r < w.store.length) : ∃ xs, w.store[r]? = some xs := ⟨_, List.getElem?_eq_getElem h⟩

theorem closed_iff {S : Nat → Prop} {w : World} : mem.Closed S w ↔ (∀ (r : Nat) (xs : List Value), S r → w.store[r]? = some xs → ∀ t ∈ Holds.refs xs, S t) ∧ ∀ t ∈ Holds.refs w.rest, S t :=
  ⟨fun h => ⟨fun _ _ hr hx => (only_iff (X := List Value)).1 (h.cells hr hx), (only_iff (X := Rest)).1 h.rest⟩,
    fun h => ⟨fun hr hx => (only_iff (X := List Value)).2 (h.1 _ _ hr hx), (only_iff (X := Rest)).2 h.2⟩⟩

theorem world_whole (w : World) : mem.Whole w :=
  ⟨fun hx => (only_iff (X := List Value)).2 fun t ht => has_iff.2 (w.cells hx t ht), (only_iff (X := Rest)).2 fun t ht => has_iff.2 (w.kept t ht)⟩

theorem waiting_only {S : Nat → Prop} {g : Going} : Only mem.onWaiting S g ↔ ∀ t ∈ Holds.refs g.task, S t := by
  rw [← only_iff]
  exact ⟨fun h s t hst => congrArg Going.task (h s t hst), fun h s t hst => congrArg (fun x => ({ g with task := x } : Going)) (h s t hst)⟩

/-! ## What an instruction can get to -/

def Did.Inside (S : Nat → Prop) (w : World) : Did → Prop
  | .gives v a => (∀ t ∈ Holds.refs v, S t) ∧ ∀ t ∈ Holds.refs a, S t
  | .makes xs => ∀ t ∈ Holds.refs xs, S t
  | .puts r xs => (S r ∧ r < w.store.length) ∧ ∀ t ∈ Holds.refs xs, S t
  | .calls _ us => ∀ t ∈ Holds.refs us, S t
  | .asks | .stops => True

theorem refs_nil : ∀ t ∈ Holds.refs ([] : List Value), False := fun _ h => by cases h
theorem refs_cons {v : Value} {vs : List Value} {t : Nat} : t ∈ Holds.refs (v :: vs) ↔ t ∈ Holds.refs v ∨ t ∈ Holds.refs vs := List.mem_append

theorem refs_rest {a : Rest} {t : Nat} : t ∈ Holds.refs a ↔ t ∈ Holds.refs a.kept ∨ t ∈ Holds.refs a.deps ∨ t ∈ Holds.refs a.log := by
  show t ∈ Holds.refs a.kept ++ (Holds.refs a.deps ++ Holds.refs a.log) ↔ _
  rw [List.mem_append, List.mem_append]

theorem act_inside {S : Nat → Prop} {w : World} (hc : ∀ (r : Nat) (xs : List Value), S r → w.store[r]? = some xs → ∀ t ∈ Holds.refs xs, S t) (hr : ∀ t ∈ Holds.refs w.rest, S t) {op : Op} {vs : List Value}
    (hvs : ∀ t ∈ Holds.refs vs, S t) : (act w op vs).Inside S w := by
  have elem {xs : List Value} {i : Nat} (h : ∀ t ∈ Holds.refs xs, S t) : ∀ t ∈ Holds.refs (xs[i]?.getD .undef), S t := by
    cases hx : xs[i]? with
    | none => exact fun _ h => by cases h
    | some v => exact fun t ht => h t (List.mem_flatMap.2 ⟨v, List.mem_of_getElem? hx, ht⟩)
  unfold act
  split
  · exact ⟨fun _ h => (by cases h), hr⟩
  · exact hvs
  · exact hvs
  · exact hvs
  · exact fun _ h => by cases h
  · next r =>
    have hS : S r := hvs r List.mem_cons_self
    split
    · next xs hx => exact ⟨elem (hc r xs hS hx), hr⟩
    · trivial
  · next i r v =>
    have hS : S r := hvs r List.mem_cons_self
    split
    · next xs hx =>
      refine ⟨⟨hS, (List.getElem?_eq_some_iff.1 hx).1⟩, fun t ht => ?_⟩
      obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact hc r xs hS hx t (List.mem_flatMap.2 ⟨u, hu, ht⟩)
      · refine hvs t (refs_cons.2 (.inr (refs_cons.2 (.inl ?_))))
        assumption
    · trivial
  · exact ⟨fun _ h => (by cases h), hr⟩
  · exact ⟨fun _ h => (by cases h), hr⟩
  · exact hvs
  · refine ⟨fun _ h => (by cases h), fun t ht => ?_⟩
    rcases refs_rest.1 ht with h | h | h
    · exact hr t (refs_rest.2 (.inl h))
    · exact hr t (refs_rest.2 (.inr (.inl h)))
    · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 hu with hu | hu
      · exact hr t (refs_rest.2 (.inr (.inr (List.mem_flatMap.2 ⟨u, hu, ht⟩))))
      · exact hvs t (List.mem_flatMap.2 ⟨u, hu, ht⟩)
  · exact ⟨fun _ h => (by cases h), fun t ht => hr t ht⟩
  · exact ⟨fun _ h => (by cases h), hr⟩
  · exact ⟨fun _ h => (by cases h), fun t ht => hr t ht⟩
  · trivial
  · next v =>
    split
    · refine ⟨fun t ht => hvs t (List.mem_append_left _ ht), fun t ht => ?_⟩
      rcases refs_rest.1 ht with h | h
      · exact hvs t h
      · exact hr t (refs_rest.2 (.inr h))
    · next u us hk =>
      refine ⟨fun t ht => hr t (refs_rest.2 (.inl ?_)), hr⟩
      rw [hk]; exact List.mem_append_left _ ht
  · split
    · exact ⟨fun _ h => (by cases h), hr⟩
    · refine ⟨fun _ h => (by cases h), fun t ht => ?_⟩
      rcases refs_rest.1 ht with h | h | h
      · exact hr t (refs_rest.2 (.inl h))
      · obtain ⟨us, hu, ht⟩ := List.mem_flatMap.1 h
        cases List.mem_singleton.1 hu; exact hvs t ht
      · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 h
        rcases List.mem_append.1 hu with hu | hu
        · exact hr t (refs_rest.2 (.inr (.inr (List.mem_flatMap.2 ⟨u, hu, ht⟩))))
        · cases List.mem_singleton.1 hu; cases ht
  · trivial

/-! ## The steps, one by one -/

/-- How a step of `g` can end. -/
inductive StepOf (g : Going) : Progress Going Value World Num Nat → Prop where
  | stops : StepOf g .stops
  | back {e} (ht : g.task = .gives e) (hw : g.whole = true) : StepOf g (.ends e g.world)
  | gives {op vs v a} (ht : g.task = .run op vs) (hw : g.whole = true) (ha : act g.world op vs = .gives v a) (h : (⟨g.world.store, a⟩ : Raw).whole = true) :
      StepOf g (.ends (.value v) ⟨⟨g.world.store, a⟩, h⟩)
  | makes {op vs xs} (ht : g.task = .run op vs) (hw : g.whole = true) (ha : act g.world op vs = .makes xs) (h : (⟨g.world.store ++ [xs], g.world.rest⟩ : Raw).whole = true) :
      StepOf g (.ends (.value (.ref g.world.store.length)) ⟨⟨g.world.store ++ [xs], g.world.rest⟩, h⟩)
  | puts {op vs r xs} (ht : g.task = .run op vs) (hw : g.whole = true) (ha : act g.world op vs = .puts r xs) (hr : r < g.world.store.length)
      (h : (⟨g.world.store.set r xs, g.world.rest⟩ : Raw).whole = true) : StepOf g (.ends (.value .undef) ⟨⟨g.world.store.set r xs, g.world.rest⟩, h⟩)
  | calls {op vs f us} (ht : g.task = .run op vs) (hw : g.whole = true) (ha : act g.world op vs = .calls f us) : StepOf g (.calls f us g.world)
  | asks {op vs} (ht : g.task = .run op vs) (hw : g.whole = true) (ha : act g.world op vs = .asks) : StepOf g (.needs fun n => some ⟨.gives (.value (.num n)), g.world⟩)

theorem gives_whole {w : World} {a : Rest} (h : ∀ t ∈ Holds.refs a, t < w.store.length) : (⟨w.store, a⟩ : Raw).whole = true := raw_whole.2 ⟨fun _ _ hx => w.cells hx, h⟩

theorem makes_whole {w : World} {xs : List Value} (h : ∀ t ∈ Holds.refs xs, t < w.store.length) : (⟨w.store ++ [xs], w.rest⟩ : Raw).whole = true := by
  refine raw_whole.2 ⟨fun r ys hx t ht => ?_, fun t ht => ?_⟩
  · simp only [List.length_append, List.length_singleton]
    have : ys ∈ w.store ++ [xs] := List.mem_of_getElem? hx
    rcases List.mem_append.1 this with hy | hy
    · obtain ⟨r', hr'⟩ := List.mem_iff_getElem?.1 hy
      exact Nat.lt_succ_of_lt (w.cells hr' t ht)
    · cases List.mem_singleton.1 hy; exact Nat.lt_succ_of_lt (h t ht)
  · simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (w.kept t ht)

theorem puts_whole {w : World} {r : Nat} {xs : List Value} (h : ∀ t ∈ Holds.refs xs, t < w.store.length) : (⟨w.store.set r xs, w.rest⟩ : Raw).whole = true := by
  refine raw_whole.2 ⟨fun r' ys hx t ht => ?_, fun t ht => ?_⟩
  · simp only [List.length_set]
    rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? hx) with hy | rfl
    · obtain ⟨r'', hr''⟩ := List.mem_iff_getElem?.1 hy
      exact w.cells hr'' t ht
    · exact h t ht
  · simp only [List.length_set]; exact w.kept t ht

theorem step_of (g : Going) : StepOf g g.step := by
  unfold Going.step
  split
  · next hw =>
    unfold Going.move
    split
    · next op vs ht =>
      have hin : (act g.world op vs).Inside (· < g.world.store.length) g.world :=
        act_inside (fun _ _ _ hx => g.world.cells hx) g.world.kept fun t h => going_whole.1 hw t (by rw [ht]; exact h)
      generalize ha : act g.world op vs = d at hin
      cases d with
      | gives v a => have h := gives_whole hin.2; simp only [Did.progress, World.of_whole h]; exact .gives ht hw ha h
      | makes xs => have h := makes_whole hin; simp only [Did.progress, World.of_whole h]; exact .makes ht hw ha h
      | puts r xs => have h := puts_whole (r := r) hin.2; simp only [Did.progress, World.of_whole h]; exact .puts ht hw ha hin.1.2 h
      | calls => exact .calls ht hw ha
      | asks => exact .asks ht hw ha
      | stops => exact .stops
    · next e ht => exact .back ht hw
  · exact .stops

/-! ## What an instruction looks at -/

/-- The objects of `V` are enough for the next step. What `useState` keeps is no object that somebody has. -/
def Going.sees (V : Nat → Prop) (g : Going) : Prop := match g.task with
  | .run (.get _) (.ref r :: _) | .run (.put _) (.ref r :: _) => V r
  | .run .state _ => False
  | _ => True

@[reducible] def foot : Footing mem where
  holds S (g : Going) := ∀ t ∈ Holds.refs g.task, S t
  sees V (g : Going) := g.sees V
  meets _ (a : Rest) (b : Rest) := b.who = a.who
  going (s : Nat → Nat) (V : Nat → Prop) (g : Going) (h : Going) := h.task = Holds.on s g.task ∧ (∀ r, V r → h.world.store[s r]? = (g.world.store[r]?).map (Holds.on s)) ∧ h.world.rest.who = g.world.rest.who
  waiting s (g : Going) (h : Going) := h.task = Holds.on s g.task

theorem is_on {s : Nat → Nat} {v u : Value} (h : ∀ r t, v = .ref r → u = .ref t → s r = s t → r = t) : (Value.on s v).is (Value.on s u) = v.is u := by
  match v, u with
  | .ref r, .ref t =>
    show decide (Value.ref (s r) = Value.ref (s t)) = decide (Value.ref r = Value.ref t)
    refine decide_eq_decide.2 ⟨fun e => ?_, fun e => by cases e; rfl⟩
    cases h r t rfl rfl (Value.ref.inj e); rfl
  | .undef, u | .bool _, u => cases u <;> rfl
  | .num n, u => cases n <;> cases u <;> rfl
  | .ref _, .undef | .ref _, .bool _ | .ref _, .num _ => rfl

/-- The same instruction in another world. -/
def Did.Goes (s : Nat → Nat) (d : Did) (d' : Did) : Prop := match d with
  | .gives v a => ∃ b, d' = .gives (Holds.on s v) b ∧ b.who = a.who
  | .makes xs => d' = .makes (Holds.on s xs)
  | .puts r xs => d' = .puts (s r) (Holds.on s xs)
  | .calls f us => d' = .calls f (Holds.on s us)
  | .asks => d' = .asks
  | .stops => True

theorem act_goes {s : Nat → Nat} {V : Nat → Prop} {u w : World} {op : Op} {vs : List Value} (hV : Going.sees V ⟨.run op vs, u⟩)
    (hc : ∀ r, V r → w.store[s r]? = (u.store[r]?).map (Holds.on s)) (hw : w.rest.who = u.rest.who)
    (ha : ∀ r t, r ∈ Holds.refs vs → t ∈ Holds.refs vs → s r = s t → r = t) : (act u op vs).Goes s (act w op (Holds.on s vs)) := by
  cases op with
  | lit n => cases vs <;> first | exact ⟨_, rfl, hw⟩ | trivial
  | make | jsx | closure | empty => rfl
  | get i =>
    match vs, hV with
    | [.ref r], hV =>
      have hc := hc r hV
      show (act u (.get i) [.ref r]).Goes s (act w (.get i) [.ref (s r)])
      simp only [act]
      cases hx : u.store[r]? with
      | none => trivial
      | some xs =>
        rw [hx] at hc
        rw [show w.store[s r]? = some (Holds.on s xs) from hc]
        refine ⟨_, ?_, hw⟩
        show Did.gives ((List.map (Holds.on s) xs)[i]?.getD .undef) _ = _
        rw [List.getElem?_map]
        cases xs[i]? <;> rfl
    | [], _ | .undef :: _, _ | .bool _ :: _, _ | .num _ :: _, _ | .ref _ :: _ :: _, _ => trivial
  | put i =>
    match vs, hV with
    | [.ref r, v], hV =>
      have hc := hc r hV
      show (act u (.put i) [.ref r, v]).Goes s (act w (.put i) [.ref (s r), Holds.on s v])
      simp only [act]
      cases hx : u.store[r]? with
      | none => trivial
      | some xs =>
        rw [hx] at hc
        rw [show w.store[s r]? = some (Holds.on s xs) from hc]
        show Did.puts (s r) ((List.map (Holds.on s) xs).set i (Holds.on s v)) = Did.puts (s r) (List.map (Holds.on s) (xs.set i v))
        rw [List.map_set]
    | [], _ | .undef :: _, _ | .bool _ :: _, _ | .num _ :: _, _ | [.ref _], _ | .ref _ :: _ :: _ :: _, _ => trivial
  | is =>
    match vs with
    | [v, u'] =>
      refine ⟨_, ?_, hw⟩
      show Did.gives (.bool ((Value.on s v).is (Value.on s u'))) _ = _
      rw [is_on fun r t hr ht => ha r t (by subst hr; exact List.mem_cons_self) (by subst hr ht; exact List.mem_cons_of_mem _ List.mem_cons_self)]
      rfl
    | [] | [_] | _ :: _ :: _ :: _ => trivial
  | over =>
    match vs with
    | [.num n] => exact ⟨_, rfl, hw⟩
    | [] | .undef :: _ | .bool _ :: _ | .ref _ :: _ | .num _ :: _ :: _ => trivial
  | call => rfl
  | print => exact ⟨_, rfl, hw⟩
  | name =>
    match vs with
    | [.num n] => exact ⟨_, rfl, rfl⟩
    | [] | .undef :: _ | .bool _ :: _ | .ref _ :: _ | .num _ :: _ :: _ => trivial
  | who =>
    match vs with
    | [] => refine ⟨_, ?_, hw⟩; show Did.gives (.num w.rest.who) _ = Did.gives (.num u.rest.who) _; rw [hw]
    | _ :: _ => trivial
  | react i =>
    match vs with
    | [] => exact ⟨_, rfl, hw⟩
    | _ :: _ => trivial
  | ask => cases vs <;> first | rfl | trivial
  | state => exact hV.elim
  | effect =>
    show (if u.rest.deps = [vs] then Did.gives .undef u.rest else _).Goes s (if w.rest.deps = [Holds.on s vs] then Did.gives .undef w.rest else _)
    split <;> split <;> exact ⟨_, rfl, hw⟩

theorem sees_of {V : Nat → Prop} {g : Going} {op : Op} {vs : List Value} (ht : g.task = .run op vs) (h : g.sees V) : Going.sees V ⟨.run op vs, g.world⟩ := by
  unfold Going.sees at h ⊢; rw [ht] at h; exact h

/-- Only the object of a `put` is changed. -/
theorem puts_sees {V : Nat → Prop} {w : World} {op : Op} {vs : List Value} {r : Nat} {xs : List Value} (h : act w op vs = .puts r xs) (hV : Going.sees V ⟨.run op vs, w⟩) : V r := by
  unfold act at h
  split at h <;> first
    | (cases h; done)
    | (split at h <;> first
        | (cases h; done)
        | (cases h; exact hV))

/-! ## The laws for the blocks -/

theorem stays_same {S : Nat → Prop} {w w' : World} (hs : w'.store = w.store) (hc : mem.Closed S w) (hr : ∀ t ∈ Holds.refs w'.rest, S t) : mem.Stays S w w' := by
  have he : with_ mem S w w' = S := funext fun r => propext ⟨fun h => h.elim id fun h => absurd (has_iff.2 (by have := has_iff.1 h.2; rwa [hs] at this)) h.1, .inl⟩
  refine ⟨?_, fun r _ _ => by show w'.store[_]? = w.store[_]?; rw [hs]⟩
  rw [he]
  exact closed_iff.2 ⟨fun r xs hr hx => (closed_iff.1 hc).1 r xs hr (by rw [← hs]; exact hx), hr⟩

theorem extends_same {s : Nat → Nat} {V : Nat → Prop} {u u' w w' : World} (hu : u'.store = u.store) (hw : w'.store = w.store) (ha : Apart s (mem.Has u)) :
    Extends (mem := mem) s s V u u' w w' where
  same _ _ := rfl
  new r h := absurd (has_iff.2 (by have := has_iff.1 h.2; rwa [hu] at this)) h.1
  all r h := absurd (has_iff.2 (by have := has_iff.1 h.2; rwa [hw] at this)) h.1
  apart r t hr ht := ha r t (has_iff.2 (by have := has_iff.1 hr; rwa [hu] at this)) (has_iff.2 (by have := has_iff.1 ht; rwa [hu] at this))
  still r _ _ := by show w'.store[_]? = w.store[_]?; rw [hw]

/-- There is nothing new. -/
theorem with_old {V : Nat → Prop} {u u' : World} (hu : u'.store = u.store) {r : Nat} (h : with_ mem V u u' r) : V r :=
  h.elim id fun h => absurd (has_iff.2 (by have := has_iff.1 h.2; rwa [hu] at this)) h.1

/-- Where the objects are when both have made one more. -/
def shift (s : Nat → Nat) (a b : Nat) : Nat → Nat := fun t => if t < a then s t else b + (t - a)

theorem shift_old {s : Nat → Nat} {a b t : Nat} (h : t < a) : shift s a b t = s t := ite_eq_left h
theorem shift_new {s : Nat → Nat} {a b t : Nat} (h : ¬t < a) : shift s a b t = b + (t - a) := ite_eq_right h

theorem store_snoc {σ : List (List Value)} {xs : List Value} {r : Nat} : (σ ++ [xs])[r]? = if r < σ.length then σ[r]? else if r = σ.length then some xs else none := by
  by_cases h : r < σ.length
  · rw [ite_eq_left h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (Nat.not_lt.1 h)]
    by_cases e : r = σ.length
    · subst e; simp
    · rw [ite_eq_right e]
      have : ∃ n, r - σ.length = n + 1 := ⟨r - σ.length - 1, by omega⟩
      obtain ⟨n, hn⟩ := this
      rw [hn]; rfl

/-- Two instructions that make an object, each in its world. -/
theorem steps_makes {s : Nat → Nat} {V : Nat → Prop} {g h : Going} {xs : List Value} (hp : Places mem s g.world h.world) (hxs : ∀ t ∈ Holds.refs xs, t < g.world.store.length)
    (hc : ∀ r, V r → h.world.store[s r]? = (g.world.store[r]?).map (Holds.on s)) (hw : h.world.rest.who = g.world.rest.who)
    (hu : (⟨g.world.store ++ [xs], g.world.rest⟩ : Raw).whole = true) (hu' : (⟨h.world.store ++ [Holds.on s xs], h.world.rest⟩ : Raw).whole = true) :
    foot.Steps s V g h (.ends (.value (.ref g.world.store.length)) ⟨_, hu⟩) (.ends (.value (.ref h.world.store.length)) ⟨_, hu'⟩) := by
  generalize ha : g.world.store.length = a at hxs
  generalize hb : h.world.store.length = b
  have hlen : ∀ {r : Nat}, mem.Has (⟨⟨g.world.store ++ [xs], g.world.rest⟩, hu⟩ : World) r ↔ r < a + 1 := has_iff.trans (by rw [← ha]; exact Iff.of_eq (by simp [World.store]))
  have hlen' : ∀ {r : Nat}, mem.Has (⟨⟨h.world.store ++ [Holds.on s xs], h.world.rest⟩, hu'⟩ : World) r ↔ r < b + 1 :=
    has_iff.trans (by rw [← hb]; exact Iff.of_eq (by simp [World.store]))
  have hold : ∀ {r : Nat}, mem.Has g.world r ↔ r < a := has_iff.trans (by rw [ha])
  have hold' : ∀ {r : Nat}, mem.Has h.world r ↔ r < b := has_iff.trans (by rw [hb])
  have there : ∀ r : Nat, r < a → s r < b := fun r hr => hold'.1 (hp.there r (hold.2 hr))
  have on_xs : ∀ {ys : List Value}, (∀ t ∈ Holds.refs ys, t < a) → Holds.on (shift s a b) ys = Holds.on s ys := fun h => Holds.on_congr fun r hr => shift_old (h r hr)
  have he : End.map (mem.onValue (shift s a b)) (.value (.ref a)) = .value (.ref b) := by
    show End.value (Value.ref (shift s a b a)) = _
    rw [shift_new (Nat.lt_irrefl a), Nat.sub_self]; rfl
  refine he ▸ .ends (s' := shift s a b) ⟨fun (r : Nat) hr => shift_old (hold.1 hr), fun (r : Nat) hr => ?_, fun (r : Nat) hr => ?_, fun (r t : Nat) hr ht hrt => ?_, fun (r : Nat) hr _ => ?_⟩
    ⟨fun (r : Nat) hr => ?_, hw⟩
  · have h₁ := hlen.1 hr.2
    have h₂ : ¬r < a := fun h => hr.1 (hold.2 h)
    have h₃ : r = a := by omega
    rw [shift_new h₂, h₃, Nat.sub_self]
    exact ⟨fun h => absurd (hold'.1 h) (by omega), hlen'.2 (by omega)⟩
  · have h₁ := hlen'.1 hr.2
    have h₂ : ¬r < b := fun h => hr.1 (hold'.2 h)
    refine ⟨a, ⟨fun h => absurd (hold.1 h) (Nat.lt_irrefl a), hlen.2 (Nat.lt_succ_self a)⟩, ?_⟩
    rw [shift_new (Nat.lt_irrefl a), Nat.sub_self]
    show b = r
    omega
  · have h₁ := hlen.1 hr
    have h₂ := hlen.1 ht
    by_cases hra : r < a <;> by_cases hta : t < a
    · rw [shift_old hra, shift_old hta] at hrt; exact hp.apart r t (hold.2 hra) (hold.2 hta) hrt
    · have e : s r = b + (t - a) := (shift_old (s := s) (b := b) hra).symm.trans (hrt.trans (shift_new hta))
      have := there r hra; omega
    · have e : b + (r - a) = s t := (shift_new (s := s) (b := b) hra).symm.trans (hrt.trans (shift_old hta))
      have := there t hta; omega
    · show r = t
      omega
  · show (h.world.store ++ [_])[r]? = h.world.store[r]?
    exact List.getElem?_append_left (by rw [hb]; exact hold'.1 hr)
  · show (h.world.store ++ [Holds.on s xs])[shift s a b r]? = ((g.world.store ++ [xs])[r]?).map (Holds.on (shift s a b))
    rw [store_snoc, store_snoc, ha, hb]
    by_cases hra : r < a
    · rw [shift_old hra, ite_eq_left (there r hra), ite_eq_left hra]
      rcases hr with hr | hr
      · rw [hc r hr]
        cases hx : g.world.store[r]? with
        | none => rfl
        | some ys => exact congrArg some (on_xs fun t ht => ha ▸ g.world.cells hx t ht).symm
      · exact absurd (hold.2 hra) hr.1
    · rw [shift_new hra, ite_eq_right (by omega : ¬b + (r - a) < b), ite_eq_right hra]
      by_cases hr' : r = a
      · rw [ite_eq_left (by omega), ite_eq_left hr']; exact congrArg some (on_xs hxs).symm
      · rw [ite_eq_right (by omega), ite_eq_right hr']; rfl

/-- The same when both change an object. -/
theorem steps_puts {s : Nat → Nat} {V : Nat → Prop} {g h : Going} {r : Nat} {xs : List Value} (hp : Places mem s g.world h.world) (hr : r < g.world.store.length) (hV : V r)
    (hc : ∀ r, V r → h.world.store[s r]? = (g.world.store[r]?).map (Holds.on s)) (hw : h.world.rest.who = g.world.rest.who)
    (hu : (⟨g.world.store.set r xs, g.world.rest⟩ : Raw).whole = true) (hu' : (⟨h.world.store.set (s r) (Holds.on s xs), h.world.rest⟩ : Raw).whole = true) :
    foot.Steps s V g h (.ends (.value .undef) ⟨_, hu⟩) (.ends (.value .undef) ⟨_, hu'⟩) := by
  have hlen : ∀ {t}, mem.Has (⟨⟨g.world.store.set r xs, g.world.rest⟩, hu⟩ : World) t ↔ mem.Has g.world t := has_iff.trans ((Iff.of_eq (by simp [World.store])).trans has_iff.symm)
  have hlen' : ∀ {t}, mem.Has (⟨⟨h.world.store.set (s r) (Holds.on s xs), h.world.rest⟩, hu'⟩ : World) t ↔ mem.Has h.world t :=
    has_iff.trans ((Iff.of_eq (by simp [World.store])).trans has_iff.symm)
  have hsr : s r < h.world.store.length := has_iff.1 (hp.there r (has_iff.2 hr))

  refine .ends (F := foot) (e := .value Value.undef) (s' := s) ⟨fun _ _ => rfl, fun t ht => absurd (hlen.1 ht.2) ht.1, fun t ht => absurd (hlen'.1 ht.2) ht.1,
    fun a b ha hb => hp.apart a b (hlen.1 ha) (hlen.1 hb), fun t _ ht => ?_⟩ ⟨fun t ht => ?_, hw⟩
  · show (h.world.store.set (s r) _)[t]? = h.world.store[t]?
    exact List.getElem?_set_ne (ht r hV)
  · replace ht : V t := ht.elim id fun h => absurd (hlen.1 h.2) h.1
    show (h.world.store.set (s r) (Holds.on s xs))[s t]? = ((g.world.store.set r xs)[t]?).map (Holds.on s)
    by_cases htr : t = r
    · subst htr
      rw [List.getElem?_set_self hsr, List.getElem?_set_self hr]; rfl
    · rw [List.getElem?_set_ne (fun e => htr e.symm)]
      refine (List.getElem?_set_ne fun e => ?_).trans (hc t ht)
      by_cases htt : t < g.world.store.length
      · exact htr (hp.apart t r (has_iff.2 htt) (has_iff.2 hr) e.symm)
      · have := hc t ht
        rw [List.getElem?_eq_none (Nat.not_lt.1 htt), ← e, List.getElem?_eq_getElem hsr] at this
        cases this

theorem footing_lawful : foot.Lawful where
  value_id v := Holds.on_id (X := Value) v
  value_comp s t v := Holds.on_on (X := Value) s t v
  cell_id x := Holds.on_id (X := List Value) x
  cell_comp s t x := Holds.on_on (X := List Value) s t x
  rest_id x := Holds.on_id (X := Rest) x
  waiting_id g := congrArg (fun t => ({ g with task := t } : Going)) (Holds.on_id (Going.task g))
  waiting_comp s t g := congrArg (fun t => ({ g with task := t } : Going)) (Holds.on_on s t (Going.task g))
  value_only v := only_occurs (X := Value) v
  cell_only x := only_occurs (X := List Value) x
  value_occurs h := occurs_on (X := Value) h
  cell_occurs h := occurs_on (X := List Value) h
  undefined _ := rfl
  parts _ _ := rfl
  answer {S s vs} a _ _ := by
    show Value.truthy ((vs.map (Value.on s)).headD .undef) = Value.truthy (vs.headD .undef)
    match vs with
    | [] => rfl
    | v :: _ => cases v <;> rfl
  world_start _ _ _ := rfl
  world_back _ _ _ := rfl
  step_has {g w r} h hr := by
    have := step_of g
    have hr := has_iff.1 hr
    change (Going.step g).world? mem = some w at h
    generalize Going.step g = p at this h
    cases this <;> cases h <;> refine has_iff.2 ?_ <;> first
      | exact hr
      | (simp only [World.store, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hr)
      | (simp only [World.store, List.length_set]; exact hr)
  needs_has {g k x g' r} h hx hr := by
    have := step_of g
    rw [show Going.step g = _ from h] at this
    cases this with
    | asks => cases hx; exact hr
  holds_more h hg t ht := h t (hg t ht)
  sees_holds {V S g} hs hg _ := by
    show Going.sees _ g
    have hs : Going.sees V g := hs
    unfold Going.sees at hs ⊢
    split <;> rename_i ht
    · rw [ht] at hs; exact ⟨hs, hg _ (by rw [ht]; exact List.mem_cons_self)⟩
    · rw [ht] at hs; exact ⟨hs, hg _ (by rw [ht]; exact List.mem_cons_self)⟩
    · rw [ht] at hs; exact hs
    · trivial
  start_holds {S vs w} _ _ hvs t ht := by
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.1 ht
    exact (only_iff (X := Value)).1 (hvs v hv) t ht
  next_holds {S g g'} _ _ h := by
    have := step_of g
    rw [show Going.step g = _ from h] at this
    cases this
  needs_holds {S g k x g'} hg hc h hx := by
    have := step_of g
    rw [show Going.step g = _ from h] at this
    cases this with
    | asks => cases hx; exact ⟨fun _ h => (by cases h), stays_same rfl hc (closed_iff.1 hc).2⟩
  calls_holds {S g f vs w} hg hc h := by
    have := step_of g
    rw [show Going.step g = _ from h] at this
    cases this with
    | @calls op us _ _ ht _ ha =>
      have hin := act_inside (closed_iff.1 hc).1 (closed_iff.1 hc).2 (op := op) (vs := us) (fun t h => hg t (by rw [ht]; exact h))
      rw [ha] at hin
      refine ⟨fun v hv => (only_iff (X := Value)).2 fun t ht => .inl (hin t (List.mem_flatMap.2 ⟨v, hv, ht⟩)), waiting_only.2 fun t ht => .inl (hg t ht), stays_same rfl hc (closed_iff.1 hc).2⟩
  ends_holds {S g e w} hg hc h := by
    have := step_of g
    rw [show Going.step g = _ from h] at this
    have hcc := closed_iff.1 hc
    have inside {op vs} (ht : g.task = .run op vs) := act_inside (w := g.world) hcc.1 hcc.2 (op := op) (vs := vs) fun t h => hg t (by rw [ht]; exact h)
    cases this with
    | back ht => exact ⟨(only_iff (X := Value)).2 fun t h => .inl (hg t (by rw [ht]; exact h)), stays_same rfl hc hcc.2⟩
    | gives ht _ ha => have hin := inside ht; rw [ha] at hin; exact ⟨(only_iff (X := Value)).2 fun t h => .inl (hin.1 t h), stays_same rfl hc hin.2⟩
    | @makes _ _ xs ht _ ha hu =>
      have hin : ∀ t ∈ Holds.refs xs, S t := by have hin := inside ht; rw [ha] at hin; exact hin
      have hnew : mem.New g.world (⟨_, hu⟩ : World) g.world.store.length :=
        ⟨fun h => absurd (has_iff.1 h) (Nat.lt_irrefl _), has_iff.2 (by simp only [World.store, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)⟩
      refine ⟨(only_iff (X := Value)).2 fun t h => .inr (by cases List.mem_singleton.1 h; exact hnew), closed_iff.2 ⟨fun r ys hr hx t ht => ?_, fun t ht => .inl (hcc.2 t ht)⟩, fun r hr _ => ?_⟩
      · have hx : (g.world.store ++ [xs])[r]? = some ys := hx
        rw [store_snoc] at hx
        split at hx
        · next hlt =>
          refine .inl (hcc.1 r ys (hr.resolve_right fun h => h.1 (has_iff.2 hlt)) hx t ht)
        · split at hx <;> cases hx
          exact .inl (hin t ht)
      · show (g.world.store ++ [xs])[r]? = g.world.store[r]?
        exact List.getElem?_append_left (has_iff.1 hr)
    | @puts _ _ r xs ht _ ha hr hu =>
      have hin := inside ht
      rw [ha] at hin
      have hlen : ∀ {t}, mem.Has (⟨⟨g.world.store.set r xs, g.world.rest⟩, hu⟩ : World) t ↔ mem.Has g.world t := has_iff.trans ((Iff.of_eq (by simp [World.store])).trans has_iff.symm)
      refine ⟨(only_iff (X := Value)).2 fun _ h => (by cases h), closed_iff.2 ⟨fun r' ys hr' hx t ht => .inl ?_, fun t ht => .inl (hcc.2 t ht)⟩, fun r' hr' hS => ?_⟩
      · have hS : S r' := hr'.resolve_right fun h => h.1 (hlen.1 h.2)
        have hx : (g.world.store.set r xs)[r']? = some ys := hx
        by_cases e : r = r'
        · subst e; rw [List.getElem?_set_self hr] at hx; cases hx; exact hin.2 t ht
        · rw [List.getElem?_set_ne e] at hx; exact hcc.1 r' ys hS hx t ht
      · show (g.world.store.set r xs)[r']? = g.world.store[r']?
        exact List.getElem?_set_ne fun e => hS (by rw [← e]; exact hin.1.1)
  back_holds {S g e w} _ _ he t ht := (only_iff (X := Value)).1 he t ht
  sees_more {V V' g} h hs := by
    show Going.sees V' g
    have hs : Going.sees V g := hs
    unfold Going.sees at hs ⊢
    split <;> rename_i ht
    · rw [ht] at hs; exact h _ hs
    · rw [ht] at hs; exact h _ hs
    · rw [ht] at hs; exact hs
    · trivial
  start {s V u w vs} op hf _ _ _ := ⟨rfl, hf.cells, hf.rest⟩
  step {s V g h} hg hs hw hp := by
    obtain ⟨ht, hc, hwho⟩ := hg
    have hgw : g.whole = true := going_whole.2 fun t h => has_iff.1 (hw.1 t h)
    have hhw : h.whole = true := going_whole.2 fun t h' => by
      rw [ht, Holds.refs_on] at h'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h'
      exact has_iff.1 (hp.there r (hw.1 r hr))
    show foot.Steps s V g h g.step h.step
    cases htg : g.task with
    | gives e =>
      have e₁ : g.step = .ends e g.world := by simp only [Going.step, hgw, Going.move, htg]
      have e₂ : h.step = .ends (endOn s e) h.world := by simp only [Going.step, hhw, Going.move, ht, htg]; rfl
      rw [e₁, e₂]
      exact .ends (s' := s) (extends_same rfl rfl hp.apart) ⟨fun r hr => hc r (with_old rfl hr), hwho⟩
    | run op vs =>
      have hth : h.task = .run op (Holds.on s vs) := by rw [ht, htg]; rfl
      have hrefs : ∀ t ∈ Holds.refs vs, t < g.world.store.length := fun t h => going_whole.1 hgw t (by rw [htg]; exact h)
      have hgo := act_goes (sees_of htg hs) hc hwho fun r t hr ht => hp.apart r t (has_iff.2 (hrefs r hr)) (has_iff.2 (hrefs t ht))
      have e₁ : g.step = (act g.world op vs).progress g.world := by simp only [Going.step, hgw, Going.move, htg]
      have e₂ : h.step = (act h.world op (Holds.on s vs)).progress h.world := by simp only [Going.step, hhw, Going.move, hth]
      have hin := act_inside (w := g.world) (S := (· < g.world.store.length)) (fun _ _ _ hx => g.world.cells hx) g.world.kept (op := op) (vs := vs) hrefs
      have hin' := act_inside (w := h.world) (S := (· < h.world.store.length)) (fun _ _ _ hx => h.world.cells hx) h.world.kept (op := op) (vs := Holds.on s vs)
        fun t h' => going_whole.1 hhw t (by rw [hth]; exact h')
      rw [e₁, e₂]
      cases hd : act g.world op vs with
      | stops => exact .stops
      | asks =>
        rw [hd] at hgo
        rw [show act h.world op (Holds.on s vs) = .asks from hgo]
        exact .needs
      | calls f us =>
        rw [hd] at hgo
        rw [show act h.world op (Holds.on s vs) = .calls f (Holds.on s us) from hgo]
        exact .calls (s' := s) (extends_same rfl rfl hp.apart) ⟨fun r hr => hc r (with_old rfl hr), hwho⟩ ht
      | gives v a =>
        rw [hd] at hgo hin
        obtain ⟨b, hb, hbw⟩ := hgo
        rw [hb] at hin' ⊢
        simp only [Did.progress, World.of_whole (gives_whole hin.2), World.of_whole (gives_whole hin'.2)]
        exact .ends (F := foot) (e := .value v) (s' := s) (extends_same rfl rfl hp.apart) ⟨fun r hr => hc r (with_old rfl hr), hbw⟩
      | makes xs =>
        rw [hd] at hgo hin
        rw [show act h.world op (Holds.on s vs) = .makes (Holds.on s xs) from hgo] at hin' ⊢
        simp only [Did.progress, World.of_whole (makes_whole hin), World.of_whole (makes_whole hin')]
        exact steps_makes hp hin hc hwho _ _
      | puts r xs =>
        rw [hd] at hgo hin
        rw [show act h.world op (Holds.on s vs) = .puts (s r) (Holds.on s xs) from hgo] at hin' ⊢
        simp only [Did.progress, World.of_whole (puts_whole (r := r) hin.2), World.of_whole (puts_whole (r := s r) hin'.2)]
        exact steps_puts hp hin.1.1 (puts_sees hd (sees_of htg hs)) hc hwho _ _
  back {s V u w g h e} _ hf _ _ _ _ := ⟨rfl, hf.cells, hf.rest⟩
  waiting_later {s s' g h S} hg ho hs := Eq.trans hg (Holds.on_congr fun r hr => (hs r (waiting_only.1 ho r hr)).symm)
  going_self V g := by
    refine ⟨(Holds.on_id (Going.task g)).symm, fun r _ => ?_, rfl⟩
    show g.world.store[r]? = (g.world.store[r]?).map (Holds.on id)
    cases h : g.world.store[r]? with
    | none => rfl
    | some x => exact congrArg some (Holds.on_id x).symm

end ReactCompiler.Small
