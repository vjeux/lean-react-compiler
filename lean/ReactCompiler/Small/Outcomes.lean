import ReactCompiler.Small.Explore

/-!
# What a small program shows

`outcomes` goes through all runs in which objects may be reused and looks at what the log is at the end, and `shows` runs a program that remembers its blocks. When the second one has a log
that none of the first ones has, the program isn't safe (`wrong`).
-/

namespace ReactCompiler.Small

open Code Tree Rules Blocks

/-! ## The runs with reuse, and those without -/

section
variable (P : Prog) (good : List Num → List Value → Bool)

/-- Every run from here comes to an end, and then `good` says yes to what came from outside and to the log. -/
def outcomes : Nat → List Num → SState → Bool
  | 0, _, _ => false
  | n + 1, heard, x => (match step P x.1 with
    | .next c => !leaves x.2 x.1 c || outcomes n heard (c, x.2.after x.1)
    | .needs _ k => nums.all fun a => match k a with
      | some c => !leaves x.2 x.1 c || outcomes n (heard ++ [a]) (c, x.2)
      | none => true
    | .ended _ w => good heard w.rest.log
    | .stopped => false) && (reuses x).all (outcomes n heard)

/-- The same when nothing is reused. -/
def outcome : Nat → List Num → Conf (Tree.form lang) → Bool
  | 0, _, _ => false
  | n + 1, heard, c => match step P c with
    | .next c => outcome n heard c
    | .needs _ k => nums.all fun a => match k a with
      | some c => outcome n (heard ++ [a]) c
      | none => true
    | .ended _ w => good heard w.rest.log
    | .stopped => false

end

section
variable {P : Prog} {good : List Num → List Value → Bool}

theorem outcomes_reuses {X Y : State (F := Tree.form lang) mem} (h : Past.Reuses X Y) {n : Nat} {heard : List Num} {x : SState} (hx : SState.real x = X)
    (ho : outcomes P good n heard x = true) : ∃ n' x', SState.real x' = Y ∧ outcomes P good n' heard x' = true := by
  induction h generalizing n x with
  | nothing => exact ⟨n, x, hx, ho⟩
  | @objects f p w w' below o c calls s d hc hr _ ih =>
    obtain ⟨c₀, o₀⟩ := x
    cases hx
    rcases nexts_reuses hc hr with h' | ⟨x', hx', h'⟩
    · exact ih h'.symm ho
    · cases n with
      | zero => cases ho
      | succ n =>
        unfold outcomes at ho
        simp only [Bool.and_eq_true] at ho
        exact ih h' (List.all_eq_true.1 ho.2 x' hx')

theorem outcomes_to {X Y : (reusing mem P).State} {t : List (Going × Num)} (h : (reusing mem P).To X t Y) {n : Nat} {heard : List Num} {x : SState} (hx : SState.real x = X)
    (ho : outcomes P good n heard x = true) : ∃ n' x', SState.real x' = Y ∧ outcomes P good n' (heard ++ t.map Prod.snd) x' = true := by
  induction h generalizing n heard x with
  | here => exact ⟨n, x, hx, by rw [List.map_nil, List.append_nil]; exact ho⟩
  | next h _ ih =>
    obtain ⟨d, hr, hs, hl, he⟩ := h
    obtain ⟨n', ⟨c, o⟩, rfl, ho⟩ := outcomes_reuses hr hx ho
    cases n' with
    | zero => cases ho
    | succ n' =>
      unfold outcomes at ho
      have hs : step P c = .next _ := hs
      simp only [hs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ho
      refine ih ?_ (ho.1.resolve_left fun h => by have := (leaves_iff.2 hl).symm.trans h; cases this)
      show (_, _) = _
      rw [real_after P]
      exact Prod.ext rfl he.symm
  | @gets s g a s' t u hw h _ ih =>
    obtain ⟨g', k, hs, hk, hl, he⟩ := h
    obtain ⟨c, o⟩ := x
    cases hx
    cases n with
    | zero => cases ho
    | succ n =>
      unfold outcomes at ho
      have hs : step P c = .needs g' k := hs
      simp only [hs, Bool.and_eq_true] at ho
      have ho := List.all_eq_true.1 ho.1 a (mem_nums a)
      simp only [hk, Bool.or_eq_true, Bool.not_eq_true'] at ho
      obtain ⟨n', x', hx', ho⟩ := ih (x := (s'.1, o)) (Prod.ext rfl he.symm) (ho.resolve_left fun h => by have := (leaves_iff.2 hl).symm.trans h; cases this)
      refine ⟨n', x', hx', ?_⟩
      rw [List.append_assoc] at ho
      exact ho

theorem outcomes_all {n : Nat} {g : Going} (h : outcomes P good n [] (begin_ g) = true) {t : List (Going × Num)} {Y : State (F := Tree.form lang) mem}
    (ht : (reusing mem P).To ((reusing mem P).start g) t Y) :
    (∀ e w, (reusing mem P).ends Y e w → good (t.map Prod.snd) (World.rest w).log = true) ∧ ¬(reusing mem P).stops Y := by
  have hstart : SState.real (begin_ g) = (reusing mem P).start g := by
    show (_, SPast.real {}) = (_, _)
    unfold SPast.real
    congr 2
    · funext _ _; exact propext ⟨fun h => (by cases h), fun h => h.elim⟩
    · funext _; exact propext ⟨fun h => (by cases h), fun h => h.elim⟩
  obtain ⟨n, x, hx, ho⟩ := outcomes_to ht hstart h
  rw [List.nil_append] at ho
  constructor
  · rintro e w ⟨d, hr, hs⟩
    obtain ⟨n, x, rfl, ho⟩ := outcomes_reuses hr hx ho
    cases n with
    | zero => cases ho
    | succ n =>
      unfold outcomes at ho
      have hs : step P x.1 = .ended e w := hs
      simp only [hs, Bool.and_eq_true] at ho
      exact ho.1
  · rintro ⟨d, hr, hs⟩
    obtain ⟨n, x, rfl, ho⟩ := outcomes_reuses hr hx ho
    cases n with
    | zero => cases ho
    | succ n =>
      unfold outcomes at ho
      have hs : step P x.1 = .stopped := hs
      simp only [hs, Bool.and_eq_true] at ho
      cases ho.1

theorem outcome_succ {n : Nat} {heard : List Num} {c : Conf (Tree.form lang)} : outcome P good (n + 1) heard c = match step P c with
    | .next c => outcome P good n heard c
    | .needs _ k => nums.all fun a => match k a with
      | some c => outcome P good n (heard ++ [a]) c
      | none => true
    | .ended _ w => good heard w.rest.log
    | .stopped => false := rfl

theorem outcome_all {n : Nat} {c d : (plain P).State} {t : List (Going × Num)} (ht : (plain P).To c t d) {heard : List Num} (h : outcome P good n heard c = true) :
    (∀ e w, (plain P).ends d e w → good (heard ++ t.map Prod.snd) (World.rest w).log = true) ∧ ¬(plain P).stops d := by
  induction ht generalizing n heard with
  | @here c =>
    cases n with
    | zero => cases h
    | succ n =>
      replace h := (outcome_succ (P := P) (good := good) (n := n) (heard := heard) (c := c)).symm.trans h
      refine ⟨fun e w hs => ?_, fun hs => ?_⟩
      · have hs : step P c = .ended e w := hs
        rw [hs] at h; rw [List.map_nil, List.append_nil]; exact h
      · have hs : step P c = .stopped := hs
        rw [hs] at h; cases h
  | @next c c' t d hs _ ih =>
    cases n with
    | zero => cases h
    | succ n =>
      replace h := (outcome_succ (P := P) (good := good) (n := n) (heard := heard) (c := c)).symm.trans h
      have hs : step P c = .next c' := hs
      rw [hs] at h
      exact ih h
  | @gets c g a c' t d _ hs _ ih =>
    obtain ⟨g', k, hs, hk⟩ := hs
    cases n with
    | zero => cases h
    | succ n =>
      replace h := (outcome_succ (P := P) (good := good) (n := n) (heard := heard) (c := c)).symm.trans h
      have hs : step P c = .needs g' k := hs
      rw [hs] at h
      have h := List.all_eq_true.1 h a (mem_nums a)
      simp only [hk] at h
      have := ih h
      rw [List.append_assoc] at this
      exact this

end

/-! ## A program that remembers -/

abbrev SCache := List (Nat × Entry lang)

/-- The newest entry for a block counts. -/
def cache (l : SCache) : Cache lang := fun b => (l.find? fun q => Nat.beq b q.1).map Prod.snd

structure SCaches where
  now : List (World × SCache) := []
  left : List (Nat × World × SCache) := []

def SCaches.real (k : SCaches) : Caches lang := ⟨k.now.map fun q => (q.1, cache q.2), fun f u κ => ∃ q ∈ k.left, f = q.1 ∧ u = q.2.1 ∧ κ = cache q.2.2⟩

def keep (l : SCache) (p : Place) : SCache := match Blocks.leaves p with
  | some (s, vars) => match dependencies s vars with
    | some deps => (s.id, ⟨deps, (outputs s).map vars⟩) :: l
    | none => l
  | none => l

theorem cache_keep (l : SCache) (p : Place) : cache (keep l p) = (cache l).after p := by
  unfold keep Cache.after
  cases Blocks.leaves p with
  | none => rfl
  | some q =>
    obtain ⟨s, vars⟩ := q
    simp only
    cases dependencies s vars with
    | none => rfl
    | some deps =>
      funext b
      show Option.map _ (List.find? _ (_ :: l)) = if b = s.id then _ else cache l b
      rw [List.find?_cons]
      by_cases h : b = s.id
      · rw [ite_eq_left h, show Nat.beq b s.id = true from h ▸ Nat.beq_refl b]; rfl
      · rw [ite_eq_right h, show Nat.beq b s.id = false from Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)]; rfl

def SCaches.after (κ : SCache) (k : SCaches) : Conf (Tree.form lang) → SCaches
  | ⟨.instr g, _⟩ => match Going.step g with
    | .calls _ _ w => { k with now := (w, κ) :: k.now }
    | _ => k
  | ⟨.function f p _, _⟩ => match k.now with
    | [] => k
    | (u, κ) :: now => match turn p with
      | .ends _ => ⟨now, (f, u, κ) :: k.left⟩
      | _ => { k with now := (u, keep κ p) :: now }

theorem caches_after (κ : SCache) (k : SCaches) (c : Conf (Tree.form lang)) : (k.after κ c).real = k.real.after (cache κ) c := by
  obtain ⟨now, b⟩ := c
  cases now with
  | instr g =>
    cases hg : Going.step g <;> have hg' : lang.step g = _ := hg <;> simp only [SCaches.after, Caches.after, hg, hg'] <;> rfl
  | function f p w =>
    cases hk : k.now with
    | nil =>
      have hk' : k.real.now = [] := by show k.now.map _ = _; rw [hk]; rfl
      simp only [SCaches.after, Caches.after, hk, hk']
    | cons q now =>
      obtain ⟨u, l⟩ := q
      have hk' : k.real.now = (u, cache l) :: now.map fun q => (q.1, cache q.2) := by show k.now.map _ = _; rw [hk]; rfl
      have same : SCaches.real { k with now := (u, keep l p) :: now } = { k.real with now := (u, (cache l).after p) :: now.map fun q => (q.1, cache q.2) } := by
        unfold SCaches.real
        exact congrArg (fun κ' => (⟨(u, κ') :: now.map fun q => (q.1, cache q.2), fun f u κ => ∃ q ∈ k.left, f = q.1 ∧ u = q.2.1 ∧ κ = cache q.2.2⟩ : Caches lang)) (cache_keep l p)
      cases hp : turn p with
      | ends e =>
        simp only [SCaches.after, Caches.after, hk, hk', hp]
        unfold SCaches.real
        congr 1
        funext h v κ'
        refine propext ⟨?_, ?_⟩
        · rintro ⟨q, hq, h₁, h₂, h₃⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact .inr ⟨h₁, h₂, h₃⟩
          · exact .inl ⟨q, hq, h₁, h₂, h₃⟩
        · rintro (⟨q, hq, h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
          · exact ⟨q, List.mem_cons_of_mem _ hq, h₁, h₂, h₃⟩
          · exact ⟨_, List.mem_cons_self, h₁, h₂, h₃⟩
      | goes | runs | stops => simp only [SCaches.after, Caches.after, hk, hk', hp]; exact same

section
variable (P : Prog) (same : Value → Value → Prop) [∀ v w, Decidable (same v w)]

def sameAll : List Value → List Value → Bool
  | [], [] => true
  | v :: vs, w :: ws => decide (same v w) && sameAll vs ws
  | _, _ => false

/-- A block is skipped if it can be. -/
def skip (x : Conf (Tree.form lang) × SCaches) : Option (Conf (Tree.form lang) × SCaches) := match x with
  | (⟨.function f (.inside (.stmts (.scope s _ :: rest)) around vars) w, below⟩, k) => match k.now with
    | (_, κ) :: _ => match cache κ s.id, dependencies s vars with
      | some e, some deps => match sameAll same e.deps deps with
        | true => match done (vars.setEach (outputs s) e.gives) (.scope s :: .stmts rest :: around) with
          | .goes p => some (⟨.function f p w, below⟩, k)
          | _ => none
        | false => none
      | _, _ => none
    | [] => none
  | _ => none

/-- What the last call of this function has left. -/
def newest (k : SCaches) (c : Conf (Tree.form lang)) : SCache := match c.now with
  | .instr g => match Going.step g with
    | .calls f _ _ => match k.left.find? fun q => Nat.beq q.1 f with
      | some q => q.2.2
      | none => []
    | _ => []
  | _ => []

/-- There is one instance of each component. -/
abbrev near : World → World → Prop := fun _ _ => True

theorem sameAll_pairs : ∀ {vs ws : List Value}, sameAll same vs ws = true → Pairs same vs ws
  | [], [], _ => .nil
  | v :: vs, w :: ws, h => by
    simp only [sameAll, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (sameAll_pairs h.2)

theorem skip_skips {x y : Conf (Tree.form lang) × SCaches} (h : skip same x = some y) : Skips same (x.1, x.2.real) (y.1, y.2.real) := by
  unfold skip at h
  split at h
  · next f s body rest around vars w below k =>
    split at h
    · next u κ now hk =>
      split at h
      · next e deps he hd =>
        split at h
        · next hs =>
          split at h
          · next p hp =>
            cases h
            exact .mk (by show k.now.map _ = _; rw [hk]; rfl) he hd (sameAll_pairs same hs) hp
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The log at the end of the run that skips all that it can, when these numbers come from outside. -/
def shows : Nat → List Num → Conf (Tree.form lang) × SCaches → Option (List Value)
  | 0, _, _ => none
  | n + 1, answers, x => match skip same x with
    | some y => shows n answers y
    | none => match step P x.1 with
      | .next c => shows n answers (c, x.2.after (newest x.2 x.1) x.1)
      | .needs _ k => match answers with
        | a :: answers => match k a with
          | some c => shows n answers (c, x.2)
          | none => none
        | [] => none
      | .ended _ w => match answers with
        | [] => some w.rest.log
        | _ => none
      | .stopped => none

theorem shows_to {n : Nat} {answers : List Num} {x : Conf (Tree.form lang) × SCaches} {l : List Value} (h : shows P same n answers x = some l) :
    ∃ t b e w, (remembering near same P).To (x.1, x.2.real) t b ∧ (remembering near same P).ends b e w ∧ t.map Prod.snd = answers ∧ (World.rest w).log = l := by
  induction n generalizing answers x with
  | zero => cases h
  | succ n ih =>
    unfold shows at h
    split at h
    · next y hy =>
      obtain ⟨t, b, e, w, h₁, h₂⟩ := ih h
      exact ⟨t, b, e, w, .next (R := remembering near same P) (s' := (y.1, y.2.real)) (.inr (skip_skips same hy)) h₁, h₂⟩
    · split at h
      · next c hc =>
        obtain ⟨t, b, e, w, h₁, h₂⟩ := ih h
        refine ⟨t, b, e, w, .next (R := remembering near same P) (.inl ⟨cache (newest x.2 x.1), ?_, hc, caches_after _ _ _⟩) h₁, h₂⟩
        intro g hg f vs u hs
        have hg : x.1.now = .instr g := hg
        have hs : Going.step g = .calls f vs u := hs
        unfold newest
        simp only [hg, hs]
        cases hf : x.2.left.find? fun q => Nat.beq q.1 f with
        | none => exact .inl rfl
        | some q => exact .inr ⟨q.2.1, ⟨q, List.mem_of_find?_eq_some hf, (Nat.eq_of_beq_eq_true (List.find?_some (p := fun q : Nat × World × SCache => Nat.beq q.1 f) hf)).symm, rfl, rfl⟩, trivial⟩
      · next g k hk =>
        split at h
        · next a answers =>
          split at h
          · next c hc =>
            obtain ⟨t, b, e, w, h₁, h₂, h₃, h₄⟩ := ih h
            exact ⟨(g, a) :: t, b, e, w, .gets (R := remembering near same P) (s := (x.1, x.2.real)) (s' := (c, x.2.real)) ⟨k, hk⟩ ⟨g, k, hk, hc, rfl⟩ h₁, h₂, by rw [List.map_cons, h₃], h₄⟩
          · cases h
        · cases h
      · next e w hs =>
        split at h
        · cases h; exact ⟨[], _, e, w, .here, hs, rfl, rfl⟩
        · cases h
      · cases h

end

/-! ## Not safe -/

theorem likes_bare {m : Nat → Nat → Prop} {l l' : List Value} (h : Pairs (Like m) l l') (hl : Holds.refs l = []) : l' = l := by
  induction h with
  | nil => rfl
  | @cons a _ as _ h _ ih =>
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 (show Holds.refs a ++ Holds.refs as = [] from hl)
    rw [ih h₂]
    cases h with
    | ref => cases h₁
    | same => rfl

/-- Without objects in it, a log is like no other one. -/
theorem log_same {m : Match} {d e : End Value} {u w : World} (h : likeness.Sees m (.ended d u) (.ended e w)) (hl : Holds.refs u.rest.log = []) : w.rest.log = u.rest.log := by
  cases h with
  | ended _ h => exact likes_bare h.rest.log hl

/-- No object is in one of these logs. -/
def bare (ls : List (List Value)) : Bool := ls.all fun l => (Holds.refs l).isEmpty

section
variable {P : Prog} {same : Value → Value → Prop} [∀ v w, Decidable (same v w)] {g : Going} {logs : List Num → List (List Value)} {n : Nat} {answers : List Num} {l : List Value}

omit [∀ v w, Decidable (same v w)] in
theorem starts_real : ((⟨.instr g, []⟩, ({} : SCaches).real) : Conf (Tree.form lang) × Caches lang) = (remembering near same P).start g := by
  show (_, _) = (_, _)
  unfold SCaches.real
  congr 2
  funext _ _ _
  exact propext ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => h.elim⟩

theorem heard_same {t t' : List (Going × Num)} (h : Heard likeness t' t) : t'.map Prod.snd = t.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.2]

/-- A program that shows something else when it remembers its blocks: none of its runs with reuse has this log. -/
theorem wrong (h : outcomes P (fun heard l => (logs heard).contains l) n [] (begin_ g) = true) (hs : shows P same n answers (⟨.instr g, []⟩, {}) = some l)
    (hb : bare (logs answers) = true) (hl : (logs answers).contains l = false) : ¬Safe mem likeness g P (remembering near same P) := by
  intro ⟨hc, _⟩
  obtain ⟨t, b, e, w, ht, he, ha, hw⟩ := shows_to P same hs
  rw [starts_real] at ht
  rcases hc.shows ht (.ended he) with ⟨t', a, m, s', hh, hto, hsh, hse⟩ | ⟨t₁, t₂, t', a, _, _, hto, hst⟩
  · cases hsh with
    | waits => cases hse
    | @ended e' w' hends =>
      have hgood := (outcomes_all h hto).1 e' w' hends
      rw [heard_same hh, ha] at hgood
      have hmem := List.contains_iff_mem.1 hgood
      have hbare : Holds.refs (World.rest w').log = [] := List.isEmpty_iff.1 (List.all_eq_true.1 hb _ hmem)
      rw [log_same hse hbare] at hw
      rw [hw, hl] at hgood
      cases hgood
  · exact (outcomes_all h hto).2 hst

/-- The same for the runs without reuse. -/
theorem not_exact (h : outcome P (fun heard l => (logs heard).contains l) n [] ⟨.instr g, []⟩ = true) (hs : shows P same n answers (⟨.instr g, []⟩, {}) = some l)
    (hb : bare (logs answers) = true) (hl : (logs answers).contains l = false) : ¬Exact likeness g P (remembering near same P) := by
  intro ⟨hc, _⟩
  obtain ⟨t, b, e, w, ht, he, ha, hw⟩ := shows_to P same hs
  rw [starts_real] at ht
  rcases hc.shows ht (.ended he) with ⟨t', a, m, s', hh, hto, hsh, hse⟩ | ⟨t₁, t₂, t', a, _, _, hto, hst⟩
  · cases hsh with
    | waits => cases hse
    | @ended e' w' hends =>
      have hgood := (outcome_all hto h).1 e' w' hends
      rw [List.nil_append, heard_same hh, ha] at hgood
      have hmem := List.contains_iff_mem.1 hgood
      have hbare : Holds.refs (World.rest w').log = [] := List.isEmpty_iff.1 (List.all_eq_true.1 hb _ hmem)
      rw [log_same hse hbare] at hw
      rw [hw, hl] at hgood
      cases hgood
  · exact (outcome_all hto h).2 hst

end

end ReactCompiler.Small
