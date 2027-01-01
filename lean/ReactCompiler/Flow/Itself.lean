import ReactCompiler.Flow.Draw

/-!
# A function goes along with itself

Also when the worlds are only alike. That is needed where a pass leaves a function as it was while others change.
-/

namespace ReactCompiler

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {K : Recalls L mem}

namespace Chart

variable {P : Type}

/-- What has a value in the first run has one like it in the second one. -/
def Follow (m : L.Match) (vars vars' : Vars M) : Prop := ∀ x v, vars x = some v → ∃ w, vars' x = some w ∧ L.value m v w

section
variable {m : L.Match} {vars vars' : Vars M}

theorem Follow.set (h : Follow m vars vars') (x : Nat) {v w : M.Value} (hv : L.value m v w) : Follow m (vars.set x v) (vars'.set x w) := fun y u hu => by
  simp only [Vars.set] at hu ⊢
  by_cases hy : y = x
  · simp only [hy, ite_true, Option.some.injEq] at hu ⊢; subst hu; exact ⟨w, rfl, hv⟩
  · simp only [hy, ite_false] at hu ⊢; exact h y u hu

theorem Follow.setAll {xs : List Nat} {vs ws : List M.Value} (h : Follow m vars vars') (hp : Pairs (L.value m) vs ws) : Follow m (vars.setAll xs vs) (vars'.setAll xs ws) := by
  induction xs generalizing vars vars' vs ws with
  | nil => exact h
  | cons x xs ih =>
    cases hp with
    | nil =>
      refine ih (fun y u hu => ?_) .nil
      simp only [Vars.set] at hu ⊢
      by_cases hy : y = x
      · simp only [hy, ite_true, List.head?_nil] at hu; cases hu
      · simp only [hy, ite_false] at hu ⊢; exact h y u hu
    | cons hv hp => exact ih (h.set x hv) hp

theorem Follow.finish (hL : L.Lawful) (h : Follow m vars vars') {v w : M.Value} (hv : L.value m v w) (xs : List Nat) :
    L.value m (vars.finish v xs).1 (vars'.finish w xs).1 ∧ Follow m (vars.finish v xs).2 (vars'.finish w xs).2 := by
  cases xs with
  | nil => exact ⟨hv, h⟩
  | cons x xs =>
    have hp := hL.parts hv
    simp only [Vars.finish]
    generalize M.parts v = vs at hp
    generalize M.parts w = ws at hp
    cases hp with
    | nil => exact ⟨hv, h.setAll .nil⟩
    | cons h' hp => exact ⟨h', h.setAll hp⟩

theorem Follow.source (hL : L.Lawful) (h : Follow m vars vars') {s : Source} {v : M.Value} (hv : s.get vars = some v) : ∃ w, s.get vars' = some w ∧ L.value m v w := by
  cases s with
  | var x => exact h x v hv
  | undefined => cases hv; exact ⟨_, rfl, hL.undefined m⟩
  | nothing => cases hv

theorem Follow.move (hL : L.Lawful) (h : Follow m vars vars') (moves : List (Nat × Source)) : Follow m (move moves vars) (move moves vars') := fun x v hv => by
  simp only [Chart.move] at hv ⊢
  split at hv
  · exact h.source hL hv
  · exact h x v hv

theorem Follow.read (h : Follow m vars vars') {xs : List Nat} {vs : List M.Value} (hv : vars.read xs = some vs) : ∃ ws, vars'.read xs = some ws ∧ Pairs (L.value m) vs ws := by
  induction xs generalizing vs with
  | nil => cases hv; exact ⟨[], rfl, .nil⟩
  | cons x xs ih =>
    simp only [Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨v, hx, vs', hxs, rfl⟩ := hv
    obtain ⟨w, hw, hl⟩ := h x v hx
    obtain ⟨ws, hws, hls⟩ := ih hxs
    exact ⟨w :: ws, by simp only [Vars.read, hw, hws, Option.bind_some, Option.map_some], .cons hl hls⟩

theorem Follow.pick (hL : L.Lawful) (h : Follow m vars vars') {α : Type} {ask : M.Ask} {v w : M.Value} (hv : L.value m v w) {otherwise : α} {arms : List (Nat × α)} {a : α}
    (ha : vars.pick ask v otherwise arms = some a) : vars'.pick ask w otherwise arms = some a := by
  induction arms with
  | nil => exact ha
  | cons arm arms ih =>
    simp only [Vars.pick, Option.bind_eq_some_iff] at ha ⊢
    obtain ⟨u, hu, ha⟩ := ha
    obtain ⟨u', hu', hl⟩ := h _ _ hu
    refine ⟨u', hu', ?_⟩
    rw [← hL.answer ask (.cons hv (.cons hl .nil))]
    split at ha
    · rename_i hq; rw [ite_eq_left hq]; exact ha
    · rename_i hq; rw [ite_eq_right hq]; exact ih ha

theorem Follow.swaps (h : Follow m vars vars') {n : L.Match} {s t : mem.Ref → mem.Ref} (hs : Swaps L mem m n s t) :
    Follow n (vars.map (mem.onValue s)) (vars'.map (mem.onValue t)) := fun x v hv => by
  obtain ⟨v, hv', rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨w, hw, hl⟩ := h x v hv'
  exact ⟨_, by simp only [Vars.map, hw, Option.map_some], hs.value hl⟩

end

/-- The same place, and variables that are alike. -/
inductive Alike (m : L.Match) : At M P → At M P → Prop where
  | inside {p vars vars'} (h : Follow m vars vars') : Alike m (.inside p vars) (.inside p vars')
  | ends {d e} (h : End.Alike (L.value m) d e) : Alike m (.ends d) (.ends e)

/-- Both wait for the same instruction. -/
inductive Waits (c : Chart M.Op M.Ask P) (m : L.Match) : Bool → At M P → At M P → Prop where
  | inside {p vars vars' op args x xs next caught} (hp : c.act p = .runs op args x xs next caught) (h : Follow m vars vars') : Waits c m false (.inside p vars) (.inside p vars')

theorem Alike.enter (hL : L.Lawful) {m : L.Match} {vars vars' : Vars M} (h : Follow m vars vars') (e : Edge P) : Alike m (e.enter vars) (e.enter vars') := .inside (h.move hL _)

/-- A chart goes along with itself. -/
def itself (hL : L.Lawful) (c : Chart M.Op M.Ask P) : Simulates K (F := form M P) (G := form M P) .any c c where
  At m _ p q := Alike m p q
  Waits := Waits c
  enter hp := ⟨0, .enter hL (Follow.setAll (fun _ _ h => by cases h) hp) _⟩
  after := by
    intro m calm p q d e hw he _
    refine ⟨0, ?_⟩
    cases hw with
    | inside hp h =>
      simp only [form, after, hp]
      cases he with
      | value hv =>
        obtain ⟨h₁, h₂⟩ := h.finish hL hv _
        exact .inside (h₂.set _ h₁)
      | thrown hv =>
        cases ‹Option (Option Nat × Edge P)› with
        | none => exact .ends (.thrown hv)
        | some r =>
          obtain ⟨x, e⟩ := r
          cases x with
          | none => exact .enter hL h e
          | some x => exact .enter hL (h.set x hv) e
  later := by
    intro m n calm p q hw hm
    cases hw with
    | inside hp h => exact .inside hp fun x v hv => have ⟨w, hw, hl⟩ := h x v hv; ⟨w, hw, hL.value_later hm hl⟩
  swaps := by
    intro m n s t r p q h hs
    cases h with
    | inside h => exact .inside (h.swaps hs)
    | ends h => cases h with
      | value h => exact .ends (.value (hs.value h))
      | thrown h => exact .ends (.thrown (hs.value h))
  swapsWaiting := by
    intro m n s t calm p q h hs
    cases h with
    | inside hp h => exact .inside hp (h.swaps hs)
  turn := by
    intro m r p q u w o o' h hw
    cases h with
    | ends he => exact .ends rfl .here rfl (hL.refl m) hw he
    | @inside p vars vars' h =>
      have halt (ht : c.turn (.inside p vars) = .stops) :
          Answers K (F := form M P) (G := form M P) .any c c (fun m _ p q => Alike m p q) (Waits c) m r (.inside p vars) u (.inside p vars') w o o' :=
        .stops .here (.inl ht)
      have go {e : Edge P} (ht : c.turn (.inside p vars) = .goes (e.enter vars)) (ht' : c.turn (.inside p vars') = .goes (e.enter vars')) :
          Answers K (F := form M P) (G := form M P) .any c c (fun m _ p q => Alike m p q) (Waits c) m r (.inside p vars) u (.inside p vars') w o o' :=
        .goes (r' := 0) ht' (.goes ht .here) (.inl (by omega)) (hL.refl m) hw (.enter hL h e)
      cases hp : c.act p with
      | stops => exact halt (by simp only [turn, hp])
      | returns s =>
        cases hv : s.get vars with
        | none => exact halt (by simp only [turn, hp, hv])
        | some v =>
          obtain ⟨v', hv', hl⟩ := h.source hL hv
          exact .ends (d := .value v) (e := .value v') (by simp only [form, turn, hp, hv']) .here (by simp only [form, turn, hp, hv]) (hL.refl m) hw (.value hl)
      | throws x =>
        cases hv : vars x with
        | none => exact halt (by simp only [turn, hp, hv])
        | some v =>
          obtain ⟨v', hv', hl⟩ := h x v hv
          exact .ends (d := .thrown v) (e := .thrown v') (by simp only [form, turn, hp, hv']) .here (by simp only [form, turn, hp, hv]) (hL.refl m) hw (.thrown hl)
      | goes e => exact go (e := e) (by simp only [turn, hp]) (by simp only [turn, hp])
      | asks ask x yes no =>
        cases hv : vars x with
        | none => exact halt (by simp only [turn, hp, hv])
        | some v =>
          obtain ⟨v', hv', hl⟩ := h x v hv
          have same := hL.answer ask (.cons hl .nil)
          cases hq : M.answer ask [v] with
          | true => exact go (e := yes) (by simp [turn, hp, hv, hq]) (by simp [turn, hp, hv', ← same, hq])
          | false => exact go (e := no) (by simp [turn, hp, hv, hq]) (by simp [turn, hp, hv', ← same, hq])
      | picks ask x arms otherwise =>
        cases hv : vars x with
        | none => exact halt (by simp [turn, hp, hv])
        | some v =>
          obtain ⟨v', hv', hl⟩ := h x v hv
          cases he : vars.pick ask v otherwise arms with
          | none => exact halt (by simp [turn, hp, hv, he])
          | some e => exact go (e := e) (by simp [turn, hp, hv, he]) (by simp [turn, hp, hv', h.pick hL hl he])
      | runs op args x xs next caught =>
        cases hv : vars.read args with
        | none => exact halt (by simp only [turn, hp, hv])
        | some vs =>
          obtain ⟨ws, hws, hl⟩ := h.read hv
          exact .runs (calm := false) (by simp only [form, turn, hp, hws]) .here (by simp only [form, turn, hp, hv]) trivial .here .here (hL.refl m) (K.start op hw hl) nofun (.inside hp h)

end Chart

/-- A graph goes along with itself. -/
def Graph.Function.itself (hL : L.Lawful) (f : Graph.Function M.Op M.Ask) : Simulates K (F := Graph.form M) (G := Graph.form M) .any f f :=
  f.draws.simulates f.draws (f.chart.itself hL)

/-- A tree goes along with itself. -/
def Tree.Function.itself (hL : L.Lawful) (f : Tree.Function M.Op M.Ask) : Simulates K (F := Tree.form M) (G := Tree.form M) .any f f := f.draws.simulates f.draws (f.chart.itself hL)

end ReactCompiler
