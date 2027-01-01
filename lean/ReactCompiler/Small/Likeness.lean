import ReactCompiler.Small.Laws

/-!
# When nobody can tell two worlds of the small language apart

The objects can be elsewhere, and there can be garbage on either side.
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
open Code

/-! ## Which object is which -/

/-- Which object of the first world is which one of the second. -/
structure Match where
  rel : Nat → Nat → Prop
  one : ∀ {r t t'}, rel r t → rel r t' → t = t'
  other : ∀ {r r' t}, rel r t → rel r' t → r = r'

inductive Like (m : Nat → Nat → Prop) : Value → Value → Prop where
  | ref {r t} (h : m r t) : Like m (.ref r) (.ref t)
  /-- No object. -/
  | same {v} (h : v.refs = []) : Like m v v

structure LikeRest (m : Nat → Nat → Prop) (a b : Rest) : Prop where
  who : b.who = a.who
  react : b.react = a.react
  kept : Pairs (Like m) a.kept b.kept
  deps : Pairs (Pairs (Like m)) a.deps b.deps
  log : Pairs (Like m) a.log b.log

structure LikeWorld (m : Nat → Nat → Prop) (u w : World) : Prop where
  cells : ∀ {r t}, m r t → ∃ xs ys, u.store[r]? = some xs ∧ w.store[t]? = some ys ∧ Pairs (Like m) xs ys
  rest : LikeRest m u.rest w.rest

inductive LikeTask (m : Nat → Nat → Prop) : Task → Task → Prop where
  | run {op vs ws} (h : Pairs (Like m) vs ws) : LikeTask m (.run op vs) (.run op ws)
  | gives {d e} (h : End.Alike (Like m) d e) : LikeTask m (.gives d) (.gives e)

/-- At the end an object can be missing in both. -/
structure LikeEnd (m : Nat → Nat → Prop) (u w : World) : Prop where
  cells : ∀ {r t}, m r t → (u.store[r]? = none ∧ w.store[t]? = none) ∨ ∃ xs ys, u.store[r]? = some xs ∧ w.store[t]? = some ys ∧ Pairs (Like m) xs ys
  rest : LikeRest m u.rest w.rest

section
variable {m n : Nat → Nat → Prop}

theorem Like.mono (h : ∀ r t, m r t → n r t) {v w : Value} (hv : Like m v w) : Like n v w := by
  cases hv with
  | ref hr => exact .ref (h _ _ hr)
  | same hn => exact .same hn

theorem Like.refl {v : Value} (h : ∀ t ∈ Holds.refs v, m t t) : Like m v v := by
  cases v with
  | ref r => exact .ref (h r List.mem_cons_self)
  | _ => exact .same rfl

theorem likes_refl {vs : List Value} (h : ∀ t ∈ Holds.refs vs, m t t) : Pairs (Like m) vs vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons (Like.refl fun t ht => h t (refs_cons.2 (.inl ht))) (ih fun t ht => h t (refs_cons.2 (.inr ht)))

theorem LikeRest.mono (h : ∀ r t, m r t → n r t) {a b : Rest} (hr : LikeRest m a b) : LikeRest n a b :=
  ⟨hr.who, hr.react, hr.kept.mono fun _ _ => .mono h, hr.deps.mono fun _ _ hp => hp.mono fun _ _ => .mono h, hr.log.mono fun _ _ => .mono h⟩

theorem LikeRest.refl {a : Rest} (h : ∀ t ∈ Holds.refs a, m t t) : LikeRest m a a := by
  refine ⟨rfl, rfl, likes_refl fun t ht => h t (refs_rest.2 (.inl ht)), ?_, likes_refl fun t ht => h t (refs_rest.2 (.inr (.inr ht)))⟩
  have h : ∀ t ∈ Holds.refs a.deps, m t t := fun t ht => h t (refs_rest.2 (.inr (.inl ht)))
  generalize a.deps = ds at h
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact .cons (likes_refl fun t ht => h t (List.mem_append_left _ ht)) (ih fun t ht => h t (List.mem_append_right _ ht))

theorem LikeTask.mono (h : ∀ r t, m r t → n r t) {a b : Task} (ht : LikeTask m a b) : LikeTask n a b := by
  cases ht with
  | run ht => exact .run (ht.mono fun _ _ => .mono h)
  | gives ht => exact .gives (ht.mono fun _ _ => .mono h)

/-- From the first world to the second one, and on to a third one. -/
def after (m n : Nat → Nat → Prop) : Nat → Nat → Prop := fun r t => ∃ s, m r s ∧ n s t

theorem Like.after {u v w : Value} (h : Like m u v) (h' : Like n v w) : Like (after m n) u w := by
  cases h with
  | ref h => cases h' with
    | ref h' => exact .ref ⟨_, h, h'⟩
    | same h' => cases h'
  | same h => cases h' with
    | ref => cases h
    | same => exact .same h

theorem likes_after {us vs ws : List Value} (h : Pairs (Like m) us vs) (h' : Pairs (Like n) vs ws) : Pairs (Like (after m n)) us ws :=
  Pairs.trans (R := Like m) (S := Like n) (T := Like (Small.after m n)) (fun _ _ _ h h' => Like.after h h') h h'

theorem LikeRest.after {a b c : Rest} (h : LikeRest m a b) (h' : LikeRest n b c) : LikeRest (after m n) a c :=
  ⟨h'.who.trans h.who, h'.react.trans h.react, likes_after h.kept h'.kept, Pairs.trans (R := Pairs (Like m)) (S := Pairs (Like n)) (T := Pairs (Like (Small.after m n))) (fun _ _ _ h h' => likes_after h h') h.deps h'.deps, likes_after h.log h'.log⟩

theorem ends_after {d e f : End Value} (h : End.Alike (Like m) d e) (h' : End.Alike (Like n) e f) : End.Alike (Like (after m n)) d f := by
  cases h with
  | value h => cases h' with | value h' => exact .value (h.after h')
  | thrown h => cases h' with | thrown h' => exact .thrown (h.after h')

theorem LikeTask.after {a b c : Task} (h : LikeTask m a b) (h' : LikeTask n b c) : LikeTask (after m n) a c := by
  cases h with
  | run h => cases h' with | run h' => exact .run (likes_after h h')
  | gives h => cases h' with | gives h' => exact .gives (ends_after h h')

/-- All that one has in it is matched. -/
theorem likes_refs {vs ws : List Value} (h : Pairs (Like m) vs ws) : (∀ r ∈ Holds.refs vs, ∃ t, m r t) ∧ ∀ t ∈ Holds.refs ws, ∃ r, m r t := by
  induction h with
  | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | @cons v w vs ws h _ ih =>
    constructor
    · intro r hr
      rcases refs_cons.1 hr with hr | hr
      · cases h with
        | ref h => cases List.mem_singleton.1 hr; exact ⟨_, h⟩
        | same h => rw [show Holds.refs v = [] from h] at hr; cases hr
      · exact ih.1 r hr
    · intro t ht
      rcases refs_cons.1 ht with ht | ht
      · cases h with
        | ref h => cases List.mem_singleton.1 ht; exact ⟨_, h⟩
        | same h => rw [show Holds.refs v = [] from h] at ht; cases ht
      · exact ih.2 t ht

theorem task_refs {a b : Task} (h : LikeTask m a b) : (∀ r ∈ Holds.refs a, ∃ t, m r t) ∧ ∀ t ∈ Holds.refs b, ∃ r, m r t := by
  cases h with
  | run h => exact likes_refs h
  | gives h =>
    have one {v w : Value} (h : Like m v w) : (∀ r ∈ Holds.refs v, ∃ t, m r t) ∧ ∀ t ∈ Holds.refs w, ∃ r, m r t := by
      have := likes_refs (.cons h .nil)
      exact ⟨fun r hr => this.1 r (refs_cons.2 (.inl hr)), fun t ht => this.2 t (refs_cons.2 (.inl ht))⟩
    cases h with
    | value h => exact one h
    | thrown h => exact one h

end

/-! ## Both do the same -/

theorem is_like (m : Match) {v w v' w' : Value} (h : Like m.rel v v') (h' : Like m.rel w w') : v.is w = v'.is w' := by
  cases h with
  | @ref r t h => cases h' with
    | @ref r' t' h' =>
      show decide (Value.ref r = Value.ref r') = decide (Value.ref t = Value.ref t')
      refine decide_eq_decide.2 ⟨fun e => ?_, fun e => ?_⟩
      · cases e; rw [m.one h h']
      · cases e; rw [m.other h h']
    | same h' => cases w <;> first | rfl | cases h'
  | same h => cases h' with
    | ref => cases v <;> first | rfl | (cases h; done) | (rename_i n; cases n <;> rfl)
    | same => rfl

theorem value_same (m : Match) {v w v' w' : Value} (h : Like m.rel v v') (h' : Like m.rel w w') : v = w ↔ v' = w' := by
  cases h with
  | ref h => cases h' with
    | ref h' =>
      refine ⟨fun e => ?_, fun e => ?_⟩
      · cases e; rw [m.one h h']
      · cases e; rw [m.other h h']
    | same h' => exact ⟨fun e => (by rw [← e] at h'; cases h'), fun e => (by rw [← e] at h'; cases h')⟩
  | same h => cases h' with
    | ref => exact ⟨fun e => (by rw [e] at h; cases h), fun e => (by rw [e] at h; cases h)⟩
    | same => exact Iff.rfl

theorem likes_same (m : Match) {vs ws : List Value} (h : Pairs (Like m.rel) vs ws) : ∀ {vs' ws' : List Value}, Pairs (Like m.rel) vs' ws' → (vs = vs' ↔ ws = ws') := by
  induction h with
  | nil => intro vs' ws' h'; cases h' with
    | nil => exact Iff.rfl
    | cons => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
  | cons h _ ih =>
    intro vs' ws' h'
    cases h' with
    | nil => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
    | cons h₁ h₂ => rw [List.cons.injEq, List.cons.injEq, value_same m h h₁, ih h₂]

/-- The same instruction in two worlds that are alike. -/
def Did.Like (m : Nat → Nat → Prop) (d d' : Did) : Prop := match d with
  | .gives v a => ∃ v' b, d' = .gives v' b ∧ Small.Like m v v' ∧ LikeRest m a b
  | .makes xs => ∃ ys, d' = .makes ys ∧ Pairs (Small.Like m) xs ys
  | .puts r xs => ∃ t ys, d' = .puts t ys ∧ m r t ∧ Pairs (Small.Like m) xs ys
  | .calls f us => ∃ ws, d' = .calls f ws ∧ Pairs (Small.Like m) us ws
  | .asks => d' = .asks
  | .stops => True

theorem likes_get {m : Nat → Nat → Prop} {xs ys : List Value} (h : Pairs (Like m) xs ys) (i : Nat) : Like m (xs[i]?.getD .undef) (ys[i]?.getD .undef) := by
  induction h generalizing i with
  | nil => exact .same rfl
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i

theorem likes_set {m : Nat → Nat → Prop} {xs ys : List Value} (h : Pairs (Like m) xs ys) {v w : Value} (hv : Like m v w) (i : Nat) : Pairs (Like m) (xs.set i v) (ys.set i w) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h hs ih => cases i with
    | zero => exact .cons hv hs
    | succ i => exact .cons h (ih i)

theorem act_like (m : Match) {u w : World} (hw : LikeWorld m.rel u w) {op : Op} {vs ws : List Value} (h : Pairs (Like m.rel) vs ws) : (act u op vs).Like m.rel (act w op ws) := by
  have hr := hw.rest
  cases op with
  | lit n => cases h <;> first | exact ⟨_, _, rfl, .same rfl, hr⟩ | trivial
  | make | jsx | closure => exact ⟨_, rfl, h⟩
  | empty => exact ⟨_, rfl, .nil⟩
  | get i =>
    cases h with
    | nil => trivial
    | @cons v v' _ _ h hs => cases hs with
      | cons => cases v <;> trivial
      | nil => cases h with
        | same h => cases v <;> first | trivial | cases h
        | @ref r t h =>
          obtain ⟨xs, ys, hx, hy, hp⟩ := hw.cells h
          show (act u (.get i) [.ref r]).Like m.rel (act w (.get i) [.ref t])
          simp only [act, hx, hy]
          exact ⟨_, _, rfl, likes_get hp i, hr⟩
  | put i =>
    cases h with
    | nil => trivial
    | @cons v v' _ _ h hs => cases hs with
      | nil => cases v <;> trivial
      | @cons a a' _ _ h₁ hs => cases hs with
        | cons => cases v <;> trivial
        | nil => cases h with
          | same h => cases v <;> first | trivial | cases h
          | @ref r t h =>
            obtain ⟨xs, ys, hx, hy, hp⟩ := hw.cells h
            show (act u (.put i) [.ref r, a]).Like m.rel (act w (.put i) [.ref t, a'])
            simp only [act, hx, hy]
            exact ⟨_, _, rfl, h, likes_set hp h₁ i⟩
  | is =>
    cases h with
    | nil => trivial
    | cons h hs => cases hs with
      | nil => trivial
      | cons h₁ hs => cases hs with
        | cons => trivial
        | nil => exact ⟨_, _, rfl, by rw [is_like m h h₁]; exact .same rfl, hr⟩
  | over =>
    cases h with
    | nil => trivial
    | @cons v v' _ _ h hs => cases hs with
      | cons => cases v <;> trivial
      | nil => cases h with
        | ref => trivial
        | same h => cases v <;> first | trivial | exact ⟨_, _, rfl, .same rfl, hr⟩
  | call f => exact ⟨_, rfl, h⟩
  | print => exact ⟨_, _, rfl, .same rfl, hr.who, hr.react, hr.kept, hr.deps, hr.log.append h⟩
  | name =>
    cases h with
    | nil => trivial
    | @cons v v' _ _ h hs => cases hs with
      | cons => cases v <;> trivial
      | nil => cases h with
        | ref => trivial
        | same h => cases v <;> first | trivial | exact ⟨_, _, rfl, .same rfl, rfl, hr.react, hr.kept, hr.deps, hr.log⟩
  | who =>
    cases h with
    | nil =>
      refine ⟨_, _, rfl, ?_, hr⟩
      rw [hr.who]; exact .same rfl
    | cons => trivial
  | react =>
    cases h with
    | nil => exact ⟨_, _, rfl, .same rfl, hr.who, rfl, hr.kept, hr.deps, hr.log⟩
    | cons => trivial
  | ask => cases h <;> first | rfl | trivial
  | state =>
    cases h with
    | nil => trivial
    | cons h hs => cases hs with
      | cons => trivial
      | nil =>
        have hk := hr.kept
        simp only [act]
        generalize hu : u.rest.kept = ks at hk
        generalize hv : w.rest.kept = ks' at hk
        cases hk with
        | nil => exact ⟨_, _, rfl, h, hr.who, hr.react, .cons h .nil, hr.deps, hr.log⟩
        | cons h' => exact ⟨_, _, rfl, h', hr⟩
  | effect =>
    have hd : u.rest.deps = [vs] ↔ w.rest.deps = [ws] := by
      have hp := hr.deps
      generalize u.rest.deps = ds at hp
      generalize w.rest.deps = ds' at hp
      cases hp with
      | nil => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
      | cons h₁ hs => cases hs with
        | cons => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
        | nil => rw [List.cons.injEq, List.cons.injEq, likes_same m h₁ h]
    show (if u.rest.deps = [vs] then Did.gives .undef u.rest else _).Like m.rel (if w.rest.deps = [ws] then Did.gives .undef w.rest else _)
    by_cases he : u.rest.deps = [vs]
    · rw [ite_eq_left he, ite_eq_left (hd.1 he)]; exact ⟨_, _, rfl, .same rfl, hr⟩
    · rw [ite_eq_right he, ite_eq_right fun h => he (hd.2 h)]
      exact ⟨_, _, rfl, .same rfl, hr.who, hr.react, hr.kept, .cons h .nil, hr.log.append (.cons (.same rfl) .nil)⟩

/-! ## The laws -/

/-- Where something has an object that isn't there, nothing is said. -/
def LikeGoing (m : Nat → Nat → Prop) (g h : Going) : Prop := g.whole = false ∨ LikeTask m g.task h.task ∧ LikeWorld m g.world h.world

@[reducible] def likeness : Likeness lang where
  Match := Match
  later m n := ∀ r t, m.rel r t → n.rel r t
  value m := Like m.rel
  world m := LikeWorld m.rel
  going m := LikeGoing m.rel
  waiting m (g : Going) (h : Going) := LikeTask m.rel g.task h.task
  asks m := LikeGoing m.rel
  leaves m := LikeEnd m.rel

def Match.after (m n : Match) : Match where
  rel := Small.after m.rel n.rel
  one h h' := by
    obtain ⟨s, h₁, h₂⟩ := h
    obtain ⟨s', h₁', h₂'⟩ := h'
    cases m.one h₁ h₁'
    exact n.one h₂ h₂'
  other h h' := by
    obtain ⟨s, h₁, h₂⟩ := h
    obtain ⟨s', h₁', h₂'⟩ := h'
    cases n.other h₂ h₂'
    exact m.other h₁ h₁'

/-- Each of these objects is itself. -/
def Match.self (S : Nat → Prop) : Match where
  rel r t := r = t ∧ S r
  one h h' := h.1.symm.trans h'.1
  other h h' := h.1.trans h'.1.symm

theorem LikeWorld.there {m : Nat → Nat → Prop} {u w : World} (h : LikeWorld m u w) {r t : Nat} (hm : m r t) : r < u.store.length ∧ t < w.store.length := by
  obtain ⟨_, _, hx, hy, _⟩ := h.cells hm
  exact ⟨(List.getElem?_eq_some_iff.1 hx).1, (List.getElem?_eq_some_iff.1 hy).1⟩

theorem like_whole {m : Nat → Nat → Prop} {g h : Going} (ht : LikeTask m g.task h.task) (hw : LikeWorld m g.world h.world) : g.whole = true ∧ h.whole = true :=
  ⟨going_whole.2 fun r hr => by obtain ⟨t, h⟩ := (task_refs ht).1 r hr; exact (hw.there h).1, going_whole.2 fun t hr => by obtain ⟨r, h⟩ := (task_refs ht).2 t hr; exact (hw.there h).2⟩

theorem world_self (w : World) : LikeWorld (Match.self (· < w.store.length)).rel w w where
  cells {r t} h := by
    obtain ⟨rfl, hr⟩ := h
    obtain ⟨xs, hx⟩ := has_cell hr
    exact ⟨xs, xs, hx, hx, likes_refl fun t ht => ⟨rfl, w.cells hx t ht⟩⟩
  rest := .refl fun t ht => ⟨rfl, w.kept t ht⟩

/-- Both have made one more object. -/
def Match.more (m : Match) {u w : World} (h : LikeWorld m.rel u w) : Match where
  rel r t := m.rel r t ∨ r = u.store.length ∧ t = w.store.length
  one h₁ h₂ := by
    rcases h₁ with h₁ | ⟨rfl, rfl⟩ <;> rcases h₂ with h₂ | ⟨h, rfl⟩
    · exact m.one h₁ h₂
    · have := (h_there h₁).1; omega
    · have := (h_there h₂).1; omega
    · rfl
  other h₁ h₂ := by
    rcases h₁ with h₁ | ⟨rfl, rfl⟩ <;> rcases h₂ with h₂ | ⟨rfl, h⟩
    · exact m.other h₁ h₂
    · have := (h_there h₁).2; omega
    · have := (h_there h₂).2; omega
    · rfl
where
  h_there {r t} (hm : m.rel r t) := h.there hm

theorem like_makes {m : Match} {u w : World} (h : LikeWorld m.rel u w) {xs ys : List Value} (hx : Pairs (Like m.rel) xs ys) (hu : (⟨u.store ++ [xs], u.rest⟩ : Raw).whole = true)
    (hw : (⟨w.store ++ [ys], w.rest⟩ : Raw).whole = true) : LikeWorld (m.more h).rel ⟨_, hu⟩ ⟨_, hw⟩ := by
  have hl : ∀ r t, m.rel r t → (m.more h).rel r t := fun _ _ h => .inl h
  refine ⟨fun {r t} hm => ?_, h.rest.mono hl⟩
  rcases hm with hm | ⟨rfl, rfl⟩
  · obtain ⟨hr, ht⟩ := h.there hm
    obtain ⟨xs', ys', hx', hy', hp⟩ := h.cells hm
    exact ⟨xs', ys', (List.getElem?_append_left hr).trans hx', (List.getElem?_append_left ht).trans hy', hp.mono fun _ _ => .mono hl⟩
  · exact ⟨xs, ys, List.getElem?_concat_length, List.getElem?_concat_length, hx.mono fun _ _ => .mono hl⟩

theorem like_puts {m : Match} {u w : World} (h : LikeWorld m.rel u w) {r t : Nat} (hm : m.rel r t) {xs ys : List Value} (hx : Pairs (Like m.rel) xs ys)
    (hu : (⟨u.store.set r xs, u.rest⟩ : Raw).whole = true) (hw : (⟨w.store.set t ys, w.rest⟩ : Raw).whole = true) : LikeWorld m.rel ⟨_, hu⟩ ⟨_, hw⟩ := by
  refine ⟨fun {r' t'} hm' => ?_, h.rest⟩
  obtain ⟨hr, ht⟩ := h.there hm
  by_cases e : r = r'
  · subst e
    cases m.one hm hm'
    exact ⟨xs, ys, List.getElem?_set_self hr, List.getElem?_set_self ht, hx⟩
  · have e' : t ≠ t' := fun h' => e (by subst h'; exact m.other hm hm')
    obtain ⟨xs', ys', hx', hy', hp⟩ := h.cells hm'
    exact ⟨xs', ys', (List.getElem?_set_ne e).trans hx', (List.getElem?_set_ne e').trans hy', hp⟩

theorem step_like {m : Match} {g h : Going} (hg : LikeGoing m.rel g h) : likeness.Steps m g h g.step h.step := by
  rcases hg with hg | ⟨ht, hw⟩
  · rw [show g.step = .stops by simp only [Going.step, hg]]; exact .stops
  obtain ⟨hgw, hhw⟩ := like_whole ht hw
  have refl : ∀ r t, m.rel r t → m.rel r t := fun _ _ h => h
  generalize htg : g.task = tg at ht
  generalize hth : h.task = th at ht
  cases ht with
  | @gives d e he =>
    rw [show g.step = .ends d g.world by simp only [Going.step, hgw, Going.move, htg], show h.step = .ends e h.world by simp only [Going.step, hhw, Going.move, hth]]
    exact .ends (L := likeness) (n := m) refl he hw
  | @run op vs ws hv =>
    have hl := act_like m hw (op := op) hv
    have hin := act_inside (w := g.world) (S := (· < g.world.store.length)) (fun _ _ _ hx => g.world.cells hx) g.world.kept (op := op) (vs := vs)
      fun t h' => going_whole.1 hgw t (by rw [htg]; exact h')
    have hin' := act_inside (w := h.world) (S := (· < h.world.store.length)) (fun _ _ _ hx => h.world.cells hx) h.world.kept (op := op) (vs := ws)
      fun t h' => going_whole.1 hhw t (by rw [hth]; exact h')
    rw [show g.step = (act g.world op vs).progress g.world by simp only [Going.step, hgw, Going.move, htg],
      show h.step = (act h.world op ws).progress h.world by simp only [Going.step, hhw, Going.move, hth]]
    cases hd : act g.world op vs with
    | stops => exact .stops
    | asks =>
      rw [hd] at hl
      rw [show act h.world op ws = .asks from hl]
      exact .needs fun n => .inr ⟨m, _, _, rfl, rfl, refl, .inr ⟨.gives (.value (.same rfl)), hw⟩⟩
    | calls f us =>
      rw [hd] at hl
      obtain ⟨zs, he, hp⟩ := hl
      rw [he]
      exact .calls (L := likeness) (n := m) refl hp hw (by show LikeTask m.rel g.task h.task; rw [htg, hth]; exact .run hv)
    | gives v a =>
      rw [hd] at hl hin
      obtain ⟨v', b, he, hp, hr⟩ := hl
      rw [he] at hin' ⊢
      simp only [Did.progress, World.of_whole (gives_whole hin.2), World.of_whole (gives_whole hin'.2)]
      exact .ends (L := likeness) (n := m) refl (.value hp) ⟨hw.cells, hr⟩
    | makes xs =>
      rw [hd] at hl hin
      obtain ⟨ys, he, hp⟩ := hl
      rw [he] at hin' ⊢
      simp only [Did.progress, World.of_whole (makes_whole hin), World.of_whole (makes_whole hin')]
      exact .ends (L := likeness) (n := m.more hw) (fun _ _ h => .inl h) (.value (.ref (.inr ⟨rfl, rfl⟩))) (like_makes hw hp _ _)
    | puts r xs =>
      rw [hd] at hl hin
      obtain ⟨t, ys, he, hm, hp⟩ := hl
      rw [he] at hin' ⊢
      simp only [Did.progress, World.of_whole (puts_whole (r := r) hin.2), World.of_whole (puts_whole (r := t) hin'.2)]
      exact .ends (L := likeness) (n := m) refl (.value (.same rfl)) (like_puts hw hm hp _ _)

theorem likeness_lawful : likeness.Lawful where
  refl _ _ _ h := h
  trans h h' r t hm := h' r t (h r t hm)
  value_later h hv := Like.mono h hv
  waiting_later h hg := LikeTask.mono h hg
  self g := by
    cases hg : Going.whole g with
    | false => exact ⟨.self fun _ => False, .inl hg⟩
    | true =>
      refine ⟨.self (· < (Going.world g).store.length), .inr ⟨?_, world_self _⟩⟩
      have hr := going_whole.1 hg
      cases ht : Going.task g with
      | run op vs => exact .run (likes_refl fun t h => ⟨rfl, hr t (by rw [ht]; exact h)⟩)
      | gives e =>
        have : ∀ t ∈ Holds.refs e.val, t < (Going.world g).store.length := fun t h => hr t (by rw [ht]; exact h)
        cases e with
        | value v => exact .gives (.value (.refl fun t h => ⟨rfl, this t h⟩))
        | thrown v => exact .gives (.thrown (.refl fun t h => ⟨rfl, this t h⟩))
  going_asks h := h
  asks_same {m g h k l} _ hk hl x := by
    have h₁ := step_of g
    have h₂ := step_of h
    rw [show Going.step g = _ from hk] at h₁
    rw [show Going.step h = _ from hl] at h₂
    cases h₁; cases h₂
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  world_leaves h := ⟨fun hm => .inr (h.cells hm), h.rest⟩
  comp {m n s t u} h h' := by
    refine ⟨m.after n, ?_⟩
    cases h with
    | waits h => cases h' with
      | waits h' =>
        refine .waits ?_
        rcases h with h | ⟨ht, hw⟩
        · exact .inl h
        · rcases h' with h' | ⟨ht', hw'⟩
          · rw [(like_whole ht hw).2] at h'; cases h'
          · refine .inr ⟨ht.after ht', fun {r t} hm => ?_, hw.rest.after hw'.rest⟩
            obtain ⟨s, h₁, h₂⟩ := hm
            obtain ⟨xs, ys, hx, hy, hp⟩ := hw.cells h₁
            obtain ⟨ys', zs, hy', hz, hp'⟩ := hw'.cells h₂
            rw [hy] at hy'; cases hy'
            exact ⟨xs, zs, hx, hz, likes_after hp hp'⟩
    | ended he hw => cases h' with
      | ended he' hw' =>
        refine .ended (ends_after he he') ⟨fun {r t} hm => ?_, hw.rest.after hw'.rest⟩
        obtain ⟨s, h₁, h₂⟩ := hm
        rcases hw.cells h₁ with ⟨hx, hy⟩ | ⟨xs, ys, hx, hy, hp⟩ <;> rcases hw'.cells h₂ with ⟨hy', hz⟩ | ⟨ys', zs, hy', hz, hp'⟩
        · exact .inl ⟨hx, hz⟩
        · rw [hy] at hy'; cases hy'
        · rw [hy] at hy'; cases hy'
        · rw [hy] at hy'; cases hy'
          exact .inr ⟨xs, zs, hx, hz, likes_after hp hp'⟩
  answer {m vs ws} _ h := by
    show Value.truthy (vs.headD .undef) = Value.truthy (ws.headD .undef)
    cases h with
    | nil => rfl
    | cons h => cases h with
      | ref => rfl
      | same => rfl
  undefined _ := .same rfl
  parts _ := .nil
  start _ h hw := .inr ⟨.run h, hw⟩
  step h := step_like h
  back _ he hw := .inr ⟨.gives he, hw⟩

/-- More garbage makes no difference, and only one value of the first world is like one of the second. -/
theorem sweeps : likeness.Sweeps mem where
  garbage {m u u' w} h _ hc hr := by
    refine ⟨m, fun _ _ h => h, fun {r t} hm => ?_, ?_⟩
    · obtain ⟨xs, ys, hx, hy, hp⟩ := h.cells hm
      exact ⟨xs, ys, (hc r (by show u.store[r]? ≠ none; rw [hx]; exact nofun)).trans hx, hy, hp⟩
    · have : u'.rest = u.rest := hr
      rw [this]; exact h.rest
  one {m v v' w} h h' := by
    cases h with
    | ref h => cases h' with
      | ref h' => rw [m.other h h']
      | same h' => cases h'
    | same h => cases h' with
      | ref => cases h
      | same => rfl

/-- At the end everything is like itself, so what is exact is safe. -/
theorem sees_self (e : End Value) (w : World) : ∃ m, likeness.Sees m (.ended e w) (.ended e w) := by
  refine ⟨.self fun _ => True, .ended ?_ ⟨fun {r t} h => ?_, .refl fun _ _ => ⟨rfl, trivial⟩⟩⟩
  · cases e <;> first | exact .value (.refl fun _ _ => ⟨rfl, trivial⟩) | exact .thrown (.refl fun _ _ => ⟨rfl, trivial⟩)
  · obtain ⟨rfl, _⟩ := h
    cases hx : w.store[r]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some xs => exact .inr ⟨xs, xs, rfl, rfl, likes_refl fun _ _ => ⟨rfl, trivial⟩⟩

end ReactCompiler.Small
