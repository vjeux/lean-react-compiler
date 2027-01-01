import ReactCompiler.Small.Likeness
import ReactCompiler.Blocks.Checked

/-!
# All runs of a small program

A run in which objects may be reused can go on in several ways, but for a small program these are few: `nexts_writes` and `nexts_reuses` say that `writes` and `reuses` have them all. So
Lean can go through all the runs of a program that comes to an end.
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
open Code Tree Rules

abbrev Prog := Program (Tree.form lang)
abbrev Place := At lang

/-! ## What is remembered, as data -/

structure SCall where
  began : World
  reused : List Nat

structure SPast where
  calls : List SCall := []
  made : List (Nat × Nat) := []
  kept : List Nat := []

def SCall.real (c : SCall) : Call mem := ⟨c.began, (· ∈ c.reused)⟩

def SPast.real (o : SPast) : Past mem := ⟨o.calls.map SCall.real, fun f r => (f, r) ∈ o.made, (· ∈ o.kept)⟩

abbrev SState := Conf (Tree.form lang) × SPast

def SState.real (x : SState) : State (F := Tree.form lang) mem := (x.1, x.2.real)

/-- The objects that were made between two worlds. -/
def news (u w : World) : List Nat := (List.range w.store.length).filter (Nat.ble u.store.length ·)

theorem mem_news {u w : World} {r : Nat} : r ∈ news u w ↔ mem.New u w r := by
  unfold news
  rw [List.mem_filter, List.mem_range, Nat.ble_eq]
  show _ ↔ ¬mem.Has u r ∧ mem.Has w r
  rw [has_iff, has_iff, Nat.not_lt]
  exact And.comm

section
variable (P : Prog)

/-! ## The next step -/

def nums : List Num := [.zero, .negZero, .one, .inf, .negInf]

theorem mem_nums (n : Num) : n ∈ nums := by cases n <;> simp [nums]

def writes (c : Conf (Tree.form lang)) : List (Conf (Tree.form lang)) := match step P c with
  | .next c' => [c']
  | .needs _ k => nums.filterMap k
  | _ => []

theorem nexts_writes {c c' : Conf (Tree.form lang)} (h : Writes P c c') : c' ∈ writes P c := by
  unfold writes
  rcases h with h | ⟨g, k, x, h, hx⟩
  · rw [h]; exact List.mem_cons_self
  · rw [h]; exact List.mem_filterMap.2 ⟨x, mem_nums x, hx⟩

def SPast.after (o : SPast) (c : Conf (Tree.form lang)) : SPast := match c with
  | ⟨.instr g, _⟩ => match Going.step g with
    | .calls _ _ w => { o with calls := ⟨w, []⟩ :: o.calls }
    | _ => o
  | ⟨.function f p w, _⟩ => match turn p, o.calls with
    | .ends _, c :: calls => { o with calls, made := o.made ++ (news c.began w).map (f, ·) }
    | _, _ => o

theorem real_after (o : SPast) (c : Conf (Tree.form lang)) : (o.after c).real = o.real.after P c := by
  obtain ⟨now, b⟩ := c
  cases now with
  | instr g =>
    cases hg : Going.step g with
    | calls f vs w =>
      have hg' : lang.step g = .calls f vs w := hg
      simp only [SPast.after, Past.after, hg, hg', SPast.real, List.map_cons]
      have : SCall.real ⟨w, []⟩ = ⟨w, fun _ => False⟩ := by
        unfold SCall.real
        congr 1
        funext r
        exact propext ⟨fun h => (by cases h), fun h => h.elim⟩
      rw [this]
    | _ => have hg' : lang.step g = _ := hg; simp only [SPast.after, Past.after, hg, hg']
  | function f p w =>
    cases hp : turn p with
    | ends e =>
      have hp' : (form lang).turn (P f) p = .ends e := hp
      cases hc : o.calls with
      | nil =>
        have hc' : o.real.calls = [] := by show o.calls.map SCall.real = _; rw [hc]; rfl
        simp only [SPast.after, Past.after, hp, hp', hc, hc']
      | cons c calls =>
      have hc' : o.real.calls = c.real :: calls.map SCall.real := by show o.calls.map SCall.real = _; rw [hc]; rfl
      simp only [SPast.after, Past.after, hp, hp', hc, hc', SPast.real]
      congr 1
      funext h r
      refine propext ((List.mem_append).trans (or_congr Iff.rfl ?_))
      rw [List.mem_map]
      constructor
      · rintro ⟨r', hr, e⟩
        cases e
        have := mem_news.1 hr
        exact ⟨rfl, Classical.byContradiction this.1, this.2⟩
      · rintro ⟨rfl, h₁, h₂⟩
        exact ⟨r, mem_news.2 ⟨fun h => h h₁, h₂⟩, rfl⟩
    | _ => have hp' : (form lang).turn (P f) p = _ := hp; simp only [SPast.after, Past.after, hp, hp']

/-- What stands for something else isn't changed. -/
def leaves (o : SPast) (c c' : Conf (Tree.form lang)) : Bool := o.kept.all fun r => decide ((c'.world mem).store[r]? = (c.world mem).store[r]?)

theorem leaves_iff {o : SPast} {c c' : Conf (Tree.form lang)} : leaves o c c' = true ↔ o.real.Leaves c c' := by
  unfold leaves
  rw [List.all_eq_true]
  exact ⟨fun h r hr => of_decide_eq_true (h r hr), fun h r hr => decide_eq_true (h r hr)⟩

/-! ## Objects are replaced -/

/-- The replacement that puts the second of each pair in the place of the first. -/
def swap (ps : List (Nat × Nat)) (r : Nat) : Nat := match ps.find? fun p => Nat.beq p.1 r with
  | some p => p.2
  | none => r

/-- For each of these objects one of the others, or none. -/
def picks (olds : List Nat) : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | r :: rs => picks olds rs ++ olds.flatMap fun t => (picks olds rs).map ((r, t) :: ·)

/-- Where this replacement puts an object, if it does. -/
def moves (s : Nat → Nat) (r : Nat) : Option (Nat × Nat) := if s r = r then none else some (r, s r)

theorem picked {olds : List Nat} (s : Nat → Nat) : ∀ {rs : List Nat}, (∀ r ∈ rs, s r ≠ r → s r ∈ olds) → rs.filterMap (moves s) ∈ picks olds rs
  | [], _ => List.mem_cons_self
  | r :: rs, h => by
    have ih := picked s (rs := rs) fun t ht => h t (List.mem_cons_of_mem _ ht)
    unfold picks
    by_cases hr : s r = r
    · rw [List.filterMap_cons_none (show moves s r = none from ite_eq_left hr)]; exact List.mem_append_left _ ih
    · rw [List.filterMap_cons_some (show moves s r = some (r, s r) from ite_eq_right hr)]
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨s r, h r List.mem_cons_self hr, List.mem_map.2 ⟨_, ih, rfl⟩⟩)

theorem swap_picked {s : Nat → Nat} {rs : List Nat} (h : ∀ r, s r ≠ r → r ∈ rs) : swap (rs.filterMap (moves s)) = s := by
  funext r
  unfold swap
  split
  · next p hp =>
    have h₁ := List.find?_some hp
    have h₂ := List.mem_of_find?_eq_some hp
    obtain ⟨r', _, hr'⟩ := List.mem_filterMap.1 h₂
    unfold moves at hr'
    split at hr'
    · cases hr'
    · cases hr'
      have : r' = r := Nat.eq_of_beq_eq_true h₁
      rw [← this]
  · next hn =>
    refine Classical.byContradiction fun hne => ?_
    have hr : s r ≠ r := fun e => hne e.symm
    have := List.find?_eq_none.1 hn (r, s r) (List.mem_filterMap.2 ⟨r, h r hr, ite_eq_right hr⟩)
    exact this (Nat.beq_refl r)

/-- All objects that aren't replaced, with the others in the place of those that are. -/
def swapped (s : Nat → Nat) (w : World) : World := .of ⟨(List.range w.store.length).map fun r => match w.store[r]? with
  | some xs => if s r = r then Holds.on s xs else xs
  | none => [], w.rest⟩

/-- Whether these objects can be replaced (`Past.Replaces`). -/
def fits (ps : List (Nat × Nat)) (c : SCall) (w : World) : Bool :=
  let s := swap ps
  ps.all (fun p => decide (w.store[p.2]? = (w.store[p.1]?).map (Holds.on s))) &&
  (ps.all fun p => ps.all fun q => !Nat.beq p.2 q.2 || Nat.beq p.1 q.1) &&
  (List.range c.began.store.length).all (fun r => match w.store[r]? with | some xs => decide (Holds.on s xs = xs) | none => true) &&
  decide (Holds.on s w.rest = w.rest)

def SPast.with (o : SPast) (ps : List (Nat × Nat)) (c : SCall) (calls : List SCall) : SPast where
  calls := { c with reused := c.reused ++ ps.map Prod.snd } :: calls
  made := o.made
  kept := o.kept ++ ps.map Prod.snd

/-- The states that a replacement can lead to. -/
def reuses (x : SState) : List SState := match x with
  | (⟨.function f p w, below⟩, o) => match o.calls with
    | c :: calls =>
      let olds := ((o.made.filter fun q => Nat.beq q.1 f).map Prod.snd).filter fun t => !c.reused.contains t
      (picks olds (news c.began w)).filterMap fun ps => match ps with
        | [] => none
        | _ => if fits ps c w then some (⟨.function f (p.map (Holds.on (swap ps))) (swapped (swap ps) w), below.map (·.on mem (swap ps))⟩, o.with ps c calls) else none
    | [] => []
  | _ => []

theorem on_same_value : Value.on id = id := funext fun v => Holds.on_id v

theorem place_id (p : Place) : p.map (mem.onValue id) = p := by
  have h : ∀ v : Option Value, v.map (mem.onValue id) = v := fun v => by cases v <;> first | rfl | exact congrArg some (Holds.on_id _)
  cases p with
  | inside now around v =>
    have hv : v.map (mem.onValue id) = v := funext fun x => h (v x)
    have hn : now.map (mem.onValue id) = now := by cases now <;> first | rfl | exact congrArg (Tree.Now.given _) (h _)
    show At.inside (now.map _) around (v.map _) = _
    rw [hv, hn]
  | ends e => cases e <;> exact congrArg At.ends (congrArg _ (Holds.on_id _))
  | stops => rfl

theorem layers_id (b : List (Layer (Tree.form lang))) : b.map (·.on mem id) = b := by
  refine (List.map_congr_left fun l _ => ?_).trans (List.map_id' b)
  cases l with
  | function f p => exact congrArg (Layer.function f) (place_id p)
  | instr g => exact congrArg Layer.instr (footing_lawful.waiting_id g)

theorem world_ext {u w : World} (hs : ∀ r : Nat, u.store[r]? = w.store[r]?) (hr : u.rest = w.rest) : u = w := by
  obtain ⟨⟨σ, a⟩, hu⟩ := u
  obtain ⟨⟨τ, b⟩, hw⟩ := w
  have : σ = τ := List.ext_getElem? hs
  have hr : a = b := hr
  subst this hr; rfl

theorem moved_mem {s : Nat → Nat} {u w : World} (h : ∀ r, s r ≠ r → r ∈ news u w) {p : Nat × Nat} : p ∈ (news u w).filterMap (moves s) ↔ s p.1 ≠ p.1 ∧ p.2 = s p.1 := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, _, hr⟩
    unfold moves at hr
    split at hr
    · cases hr
    · next hne => cases hr; exact ⟨hne, rfl⟩
  · rintro ⟨hne, he⟩
    refine ⟨p.1, h _ hne, ?_⟩
    unfold moves
    rw [ite_eq_right hne, ← he]

theorem nexts_reuses {f : Nat} {p : Place} {w w' : World} {below : List (Layer (Tree.form lang))} {o : SPast} {call : Call mem} {calls : List (Call mem)} {s : Nat → Nat}
    (hc : o.real.calls = call :: calls) (h : o.real.Replaces s call f w w') :
    (⟨.function f (p.map (mem.onValue s)) w', below.map (·.on mem s)⟩, o.real.with s call calls) = SState.real (⟨.function f p w, below⟩, o) ∨
      ∃ x' ∈ reuses (⟨.function f p w, below⟩, o), x'.real = (⟨.function f (p.map (mem.onValue s)) w', below.map (·.on mem s)⟩, o.real.with s call calls) := by
  obtain ⟨c, cs, hoc, rfl, rfl⟩ : ∃ c cs, o.calls = c :: cs ∧ c.real = call ∧ cs.map SCall.real = calls := by
    have hc : o.calls.map SCall.real = call :: calls := hc
    cases hoc : o.calls with
    | nil => rw [hoc] at hc; cases hc
    | cons c cs => rw [hoc] at hc; cases hc; exact ⟨c, cs, rfl, rfl, rfl⟩
  have hnew : ∀ r, s r ≠ r → r ∈ news c.began w := fun r hr => mem_news.2 ⟨fun h' => h' (h.new r hr).1, (h.new r hr).2⟩
  have hswap := swap_picked hnew
  generalize hps : (news c.began w).filterMap (moves s) = ps at hswap
  have hmem : ∀ q : Nat × Nat, q ∈ ps ↔ s q.1 ≠ q.1 ∧ q.2 = s q.1 := fun q => by rw [← hps]; exact moved_mem hnew
  have hpast : o.real.with s c.real (cs.map SCall.real) = (o.with ps c cs).real := by
    have one : ∀ t, (∃ r, s r ≠ r ∧ s r = t) ↔ t ∈ ps.map Prod.snd := fun t => by
      rw [List.mem_map]
      exact ⟨fun ⟨r, hr, e⟩ => ⟨(r, t), (hmem _).2 ⟨hr, e.symm⟩, rfl⟩, fun ⟨q, hq, e⟩ => ⟨q.1, ((hmem q).1 hq).1, ((hmem q).1 hq).2.symm.trans e⟩⟩
    unfold Past.with SPast.with SPast.real SCall.real
    simp only [List.map_cons]
    congr 1
    · congr 2
      funext t
      exact propext ((or_congr Iff.rfl (one t)).trans List.mem_append.symm)
    · funext t
      exact propext ((or_congr Iff.rfl (one t)).trans List.mem_append.symm)
  cases ps with
  | nil =>
    left
    have hs : s = id := hswap.symm
    subst hs
    have hw : w' = w := world_ext (fun r => (h.others r rfl).trans (by
      show (w.store[r]?).map (Holds.on id) = w.store[r]?
      cases w.store[r]? <;> first | rfl | exact congrArg some (Holds.on_id _))) h.still
    have hpast' : (o.with [] c cs).real = o.real := by
      unfold SPast.with SPast.real
      rw [hoc]
      simp only [List.map_nil, List.append_nil]
    rw [hw, place_id, layers_id, hpast, hpast']; rfl
  | cons q ps =>
    right
    have hw : swapped s w = w' := by
      have hraw : (⟨(List.range w.store.length).map fun r => match w.store[r]? with | some xs => if s r = r then Holds.on s xs else xs | none => [], w.rest⟩ : Raw) = w'.1 := by
        have hr : w'.1.rest = w.rest := h.still
        have hs : w'.1.store = (List.range w.store.length).map fun r => match w.store[r]? with | some xs => if s r = r then Holds.on s xs else xs | none => [] := by
          refine List.ext_getElem? fun r => ?_
          rw [List.getElem?_map]
          by_cases hlt : r < w.store.length
          · rw [List.getElem?_range hlt]
            obtain ⟨xs, hx⟩ := has_cell hlt
            show w'.store[r]? = some (match w.store[r]? with | some xs => if s r = r then Holds.on s xs else xs | none => [])
            rw [hx]
            by_cases hsr : s r = r
            · exact (h.others r hsr).trans (by show (w.store[r]?).map (Holds.on s) = _; rw [hx]; simp only [hsr, ite_true]; rfl)
            · exact (h.replaced r hsr).trans (by show w.store[r]? = _; rw [hx]; simp only [hsr, ite_false])
          · have hnone : (List.range w.store.length)[r]? = none := List.getElem?_eq_none (by rw [List.length_range]; exact Nat.not_lt.1 hlt)
            rw [hnone]
            have hsr : s r = r := Classical.byContradiction fun hne => hlt (has_iff.1 (h.new r hne).2)
            refine (h.others r hsr).trans ?_
            show (w.store[r]?).map (Holds.on s) = none
            rw [List.getElem?_eq_none (Nat.not_lt.1 hlt)]; rfl
        rw [← hs, ← hr]
      unfold swapped
      rw [hraw]
      exact World.of_whole w'.2
    have hfits : fits (q :: ps) c w = true := by
      unfold fits
      simp only [hswap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨fun a ha => ?_, fun a ha b hb => ?_⟩, fun r hr => ?_⟩, h.rest⟩
      · obtain ⟨h₁, h₂⟩ := (hmem a).1 ha
        rw [h₂]; exact h.same _ h₁
      · obtain ⟨h₁, h₂⟩ := (hmem a).1 ha
        obtain ⟨h₃, h₄⟩ := (hmem b).1 hb
        by_cases e : a.2 = b.2
        · exact .inr (by rw [h.two _ _ h₁ h₃ (by rw [← h₂, ← h₄]; exact e)]; exact Nat.beq_refl _)
        · exact .inl (Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h))
      · cases hx : w.store[r]? with
        | none => rfl
        | some xs => exact decide_eq_true (h.objects r xs (has_iff.2 (List.mem_range.1 hr)) hx)
    refine ⟨(⟨.function f (p.map (Holds.on (swap (q :: ps)))) (swapped (swap (q :: ps)) w), below.map (·.on mem (swap (q :: ps)))⟩, o.with (q :: ps) c cs), ?_, ?_⟩
    · unfold reuses
      simp only [hoc]
      refine List.mem_filterMap.2 ⟨q :: ps, ?_, ?_⟩
      · rw [← hps]
        refine picked s fun r _ hne => ?_
        rw [List.mem_filter, List.mem_map]
        refine ⟨⟨(f, s r), List.mem_filter.2 ⟨h.old r hne, Nat.beq_refl f⟩, rfl⟩, ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        exact h.once r hne
      · simp only [hfits, ite_true]
    · show (_, (o.with (q :: ps) c cs).real) = _
      rw [hswap, hw, hpast]

end

end ReactCompiler.Small
