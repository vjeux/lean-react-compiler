import ReactCompiler.Small.Explore

/-!
# What a small program shows

`outcomes` goes through all runs in which objects may be reused and looks at what the log is at the end, and `shows` runs a program that remembers its blocks. When the second one has a log
that none of the first ones has, the program isn't safe (`wrong`).
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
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
  next : Option (Ticket lang) := none
  now : List (Ticket lang × SCache) := []
  left : List (Ticket lang × SCache) := []

def SCaches.real (k : SCaches) : Caches lang := ⟨k.next, k.now.map fun q => (q.1, cache q.2), fun t κ => ∃ q ∈ k.left, t = q.1 ∧ κ = cache q.2⟩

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

section
variable (P : Prog) (component : Nat → Bool)

def SCaches.ticket (k : SCaches) (below : List (Layer (Tree.form lang))) (w : World) : Ticket lang := k.real.ticket (reacts component) below w

def SCaches.after (κ : SCache) (k : SCaches) : Conf (Tree.form lang) → SCaches
  | ⟨.instr g, b⟩ => match Going.step g with
    | .calls f _ w =>
      let t := k.ticket component b w
      { k with next := some { t with number := if asks (P f) then t.number + 1 else t.number }, now := (t, κ) :: k.now }
    | _ => k
  | ⟨.function f p _, _⟩ => match k.now with
    | [] => k
    | (t, κ) :: now => match turn p with
      | .ends _ => { k with now, left := if asks (P f) then (t, κ) :: k.left else k.left }
      | _ => { k with now := (t, keep κ p) :: now }


theorem caches_after (κ : SCache) (k : SCaches) (c : Conf (Tree.form lang)) : (k.after P component κ c).real = k.real.after (reacts component) P (cache κ) c := by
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
      obtain ⟨t, l⟩ := q
      have hk' : k.real.now = (t, cache l) :: now.map fun q => (q.1, cache q.2) := by show k.now.map _ = _; rw [hk]; rfl
      have same : SCaches.real { k with now := (t, keep l p) :: now } = { k.real with now := (t, (cache l).after p) :: now.map fun q => (q.1, cache q.2) } := by
        unfold SCaches.real
        exact congrArg (fun κ' => (⟨k.next, (t, κ') :: now.map fun q => (q.1, cache q.2), fun t κ => ∃ q ∈ k.left, t = q.1 ∧ κ = cache q.2⟩ : Caches lang)) (cache_keep l p)
      cases hp : turn p with
      | ends e =>
        simp only [SCaches.after, Caches.after, hk, hk', hp]
        unfold SCaches.real
        congr 1
        funext v κ'
        cases ha : asks (P f) with
        | false => exact propext ⟨.inl, fun h => h.elim id fun h => by cases h.1⟩
        | true =>
          refine propext ⟨?_, ?_⟩
          · rintro ⟨q, hq, h₁, h₂⟩
            rcases List.mem_cons.1 hq with rfl | hq
            · exact .inr ⟨rfl, h₁, h₂⟩
            · exact .inl ⟨q, hq, h₁, h₂⟩
          · rintro (⟨q, hq, h₁, h₂⟩ | ⟨_, h₁, h₂⟩)
            · exact ⟨q, List.mem_cons_of_mem _ hq, h₁, h₂⟩
            · exact ⟨_, List.mem_cons_self, h₁, h₂⟩
      | goes | runs | stops => simp only [SCaches.after, Caches.after, hk, hk', hp]; exact same

variable (same : Value → Value → Prop) [∀ v w, Decidable (same v w)]

def sameAll : List Value → List Value → Bool
  | [], [] => true
  | v :: vs, w :: ws => decide (same v w) && sameAll vs ws
  | _, _ => false

/-- A block is skipped if it can be. -/
def skip (x : Conf (Tree.form lang) × SCaches) : Option (Conf (Tree.form lang)) := match x.1, x.2.now with
  | ⟨.function f (.inside (.stmts (.scope s _ :: rest)) around vars) w, below⟩, (_, κ) :: _ => match cache κ s.id, dependencies s vars with
    | some e, some deps => match sameAll same e.deps deps with
      | true => match done (vars.setEach (outputs s) e.gives) (.scope s :: .stmts rest :: around) with
        | .goes p => some ⟨.function f p w, below⟩
        | _ => none
      | false => none
    | _, _ => none
  | _, _ => none

/-- The call that begins with the next step, and the ticket that it has. -/
def call (x : Conf (Tree.form lang) × SCaches) : Option (Nat × Ticket lang) := match x.1.now with
  | .instr g => match Going.step g with
    | .calls f _ w => some (f, x.2.ticket component x.1.below w)
    | _ => none
  | _ => none

/-- The newest cache with the ticket of the next call. -/
def newest (x : Conf (Tree.form lang) × SCaches) : SCache := match call component x with
  | some (f, t) => match asks (P f), x.2.left.find? fun q => Nat.beq q.1.number t.number && near q.1.began t.began with
    | true, some q => q.2
    | _, _ => []
  | none => []

/-- React refuses the next call a cache. -/
def refuses (x : Conf (Tree.form lang) × SCaches) : Bool := match call component x with
  | some (f, t) => asks (P f) && !near t.began t.began
  | none => false

theorem sameAll_pairs : ∀ {vs ws : List Value}, sameAll same vs ws = true → Pairs same vs ws
  | [], [], _ => .nil
  | v :: vs, w :: ws, h => by
    simp only [sameAll, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (sameAll_pairs h.2)

theorem skip_skips {x : Conf (Tree.form lang) × SCaches} {c : Conf (Tree.form lang)} (h : skip same x = some c) : ∃ t κ now, x.2.real.now = (t, κ) :: now ∧ Skips same κ x.1 c := by
  obtain ⟨d, k⟩ := x
  unfold skip at h
  split at h
  · next f s body rest around vars w below t κ now hd hk =>
    simp only at hd hk
    subst hd
    split at h
    · next e deps he hdeps =>
      split at h
      · next hs =>
        split at h
        · next p hp =>
          cases h
          exact ⟨t, cache κ, now.map fun q => (q.1, cache q.2), by show k.now.map _ = _; rw [hk]; rfl, .mk he hdeps (sameAll_pairs same hs) hp⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem call_some {x : Conf (Tree.form lang) × SCaches} {f : Nat} {t : Ticket lang} (h : call component x = some (f, t)) :
    ∃ g vs w, x.1.now = .instr g ∧ Going.step g = .calls f vs w ∧ t = x.2.ticket component x.1.below w := by
  unfold call at h
  split at h
  · next g hn =>
    split at h
    · next f' vs w hg => cases h; exact ⟨g, vs, w, hn, hg, rfl⟩
    · cases h
  · cases h

theorem refuses_real {x : Conf (Tree.form lang) × SCaches} (h : refuses P component x = true) : x.2.real.Refuses (reacts component) P x.1 := by
  unfold refuses at h
  split at h
  · next f t hc =>
    obtain ⟨g, vs, w, hn, hg, rfl⟩ := call_some component hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨g, f, vs, w, hn, hg, h.1, fun hnear => by have := h.2.symm.trans hnear; cases this⟩
  · cases h

theorem newest_gives (x : Conf (Tree.form lang) × SCaches) : x.2.real.Gives (reacts component) P x.1 (cache (newest P component x)) := by
  intro g hn f vs w hg
  have hc : call component x = some (f, x.2.ticket component x.1.below w) := by
    have hg : Going.step g = .calls f vs w := hg
    unfold call
    simp only [hn, hg]
  unfold newest
  simp only [hc]
  cases ha : asks (P f) with
  | false => exact .inl rfl
  | true =>
    cases hq : x.2.left.find? fun q => Nat.beq q.1.number (x.2.ticket component x.1.below w).number && near q.1.began (x.2.ticket component x.1.below w).began with
    | none => exact .inl rfl
    | some q =>
      have h := List.find?_some (p := fun q : Ticket lang × SCache => Nat.beq q.1.number (x.2.ticket component x.1.below w).number && near q.1.began (x.2.ticket component x.1.below w).began) hq
      simp only [Bool.and_eq_true] at h
      refine .inr ⟨rfl, q.1.began, ⟨q, List.mem_of_find?_eq_some hq, ?_, rfl⟩, h.2⟩
      obtain ⟨⟨u, n⟩, l⟩ := q
      exact congrArg (Ticket.mk u) (Nat.eq_of_beq_eq_true h.1).symm

/-- How a run comes to its end. -/
inductive Shown where
  | log (l : List Value)
  /-- Nothing is known of what comes. -/
  | stops
deriving DecidableEq, Repr

/-- The end of the run that skips all that it can, when these numbers come from outside. -/
def shows : Nat → List Num → Conf (Tree.form lang) × SCaches → Option Shown
  | 0, _, _ => none
  | n + 1, answers, x => match skip same x with
    | some c => shows n answers (c, x.2)
    | none => match refuses P component x with
      | true => match answers with
        | [] => some .stops
        | _ => none
      | false => match step P x.1 with
        | .next c => shows n answers (c, x.2.after P component (newest P component x) x.1)
        | .needs _ k => match answers with
          | a :: answers => match k a with
            | some c => shows n answers (c, x.2)
            | none => none
          | [] => none
        | .ended _ w => match answers with
          | [] => some (.log w.rest.log)
          | _ => none
        | .stopped => match answers with
          | [] => some .stops
          | _ => none

/-- A run that is here comes to this end. -/
def ShownAt (b : (remembering (reacts component) P same).State) : Shown → Prop
  | .log l => ∃ e w, (remembering (reacts component) P same).ends b e w ∧ (World.rest w).log = l
  | .stops => (remembering (reacts component) P same).stops b

theorem shows_to {n : Nat} {answers : List Num} {x : Conf (Tree.form lang) × SCaches} {l : Shown} (h : shows P component same n answers x = some l) :
    ∃ t b, (remembering (reacts component) P same).To (x.1, x.2.real) t b ∧ t.map Prod.snd = answers ∧ ShownAt P component same b l := by
  induction n generalizing answers x with
  | zero => cases h
  | succ n ih =>
    unfold shows at h
    split at h
    · next c hc =>
      obtain ⟨t, b, h₁, h₂⟩ := ih h
      obtain ⟨t', κ, now, hn, hs⟩ := skip_skips same hc
      exact ⟨t, b, .next (R := remembering (reacts component) P same) (s' := (c, x.2.real)) (.inr ⟨t', κ, now, hn, hs, rfl⟩) h₁, h₂⟩
    · split at h
      · next hr =>
        split at h
        · cases h; exact ⟨[], _, .here, rfl, .inr (refuses_real P component hr)⟩
        · cases h
      · split at h
        · next c hc =>
          obtain ⟨t, b, h₁, h₂⟩ := ih h
          exact ⟨t, b, .next (R := remembering (reacts component) P same) (.inl ⟨cache (newest P component x), newest_gives P component x, hc, caches_after P component _ _ _⟩) h₁, h₂⟩
        · next g k hk =>
          split at h
          · next a answers =>
            split at h
            · next c hc =>
              obtain ⟨t, b, h₁, h₂, h₃⟩ := ih h
              exact ⟨(g, a) :: t, b, .gets (R := remembering (reacts component) P same) (s := (x.1, x.2.real)) (s' := (c, x.2.real)) ⟨k, hk⟩ ⟨g, k, hk, hc, rfl⟩ h₁,
                by rw [List.map_cons, h₂], h₃⟩
            · cases h
          · cases h
        · next e w hs =>
          split at h
          · cases h; exact ⟨[], _, .here, rfl, e, w, hs, rfl⟩
          · cases h
        · next hs =>
          split at h
          · cases h; exact ⟨[], _, .here, rfl, .inl hs⟩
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

/-- Something else than these logs. -/
def Shown.other (ls : List (List Value)) : Shown → Bool
  | .log l => !ls.contains l
  | .stops => true

section
variable {P : Prog} {component : Nat → Bool} {same : Value → Value → Prop} [∀ v w, Decidable (same v w)] {g : Going} {logs : List Num → List (List Value)} {n : Nat} {answers : List Num}
  {l : Shown}

omit [∀ v w, Decidable (same v w)] in
theorem starts_real : ((⟨.instr g, []⟩, ({} : SCaches).real) : Conf (Tree.form lang) × Caches lang) = (remembering (reacts component) P same).start g := by
  show (_, _) = (_, _)
  unfold SCaches.real
  congr 2
  funext _ _
  exact propext ⟨fun ⟨_, h, _⟩ => (by cases h), fun h => h.elim⟩

theorem heard_same {t t' : List (Going × Num)} (h : Heard likeness t' t) : t'.map Prod.snd = t.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.2]

/-- When all runs of `A` come to an end with one of these logs, and this program shows something else, `A` doesn't cover it. -/
theorem not_covered {A : Runs lang} (hends : ∀ {t a}, A.To (A.start g) t a → ∀ e w, A.ends a e w → (logs (t.map Prod.snd)).contains (World.rest w).log = true)
    (hstops : ∀ {t a}, A.To (A.start g) t a → ¬A.stops a) (hs : shows P component same n answers (⟨.instr g, []⟩, {}) = some l) (hb : bare (logs answers) = true)
    (hl : l.other (logs answers) = true) : ¬Covers likeness g A (remembering (reacts component) P same) := by
  intro hc
  cases l with
  | stops =>
    obtain ⟨t, b, ht, ha, hend⟩ := shows_to P component same hs
    rw [starts_real] at ht
    obtain ⟨_, _, _, _, _, _, hto, hst⟩ := hc.stops ht hend
    exact hstops hto hst
  | log l =>
    obtain ⟨t, b, ht, ha, e, w, he, rfl⟩ := shows_to P component same hs
    rw [starts_real] at ht
    rcases hc.shows ht (.ended he) with ⟨t', a, m, s', hh, hto, hsh, hse⟩ | ⟨_, _, _, _, _, _, hto, hst⟩
    · cases hsh with
      | waits => cases hse
      | @ended e' w' hw' =>
        have hgood := hends hto e' w' hw'
        rw [heard_same hh, ha] at hgood
        have hbare : Holds.refs (World.rest w').log = [] := List.isEmpty_iff.1 (List.all_eq_true.1 hb _ (List.contains_iff_mem.1 hgood))
        simp only [Shown.other, log_same hse hbare, hgood, Bool.not_true] at hl
        cases hl
    · exact hstops hto hst

/-- A program that shows something else when it remembers its blocks: none of its runs with reuse has this log. -/
theorem wrong (h : outcomes P (fun heard l => (logs heard).contains l) n [] (begin_ g) = true) (hs : shows P component same n answers (⟨.instr g, []⟩, {}) = some l)
    (hb : bare (logs answers) = true) (hl : l.other (logs answers) = true) : ¬Safe mem likeness g P (remembering (reacts component) P same) := fun hsafe =>
  not_covered (A := reusing mem P) (fun ht => (outcomes_all h ht).1) (fun ht => (outcomes_all h ht).2) hs hb hl hsafe.1

/-- The same for the runs without reuse. -/
theorem not_exact (h : outcome P (fun heard l => (logs heard).contains l) n [] ⟨.instr g, []⟩ = true) (hs : shows P component same n answers (⟨.instr g, []⟩, {}) = some l)
    (hb : bare (logs answers) = true) (hl : l.other (logs answers) = true) : ¬Exact likeness g P (remembering (reacts component) P same) := fun hexact =>
  not_covered (A := plain P) (fun ht => by have := (outcome_all ht h).1; simpa only [List.nil_append] using this) (fun ht => (outcome_all ht h).2) hs hb hl hexact.1

end

end ReactCompiler.Small
