import Facts.Ending
import ReactCompiler.Code.Likeness

/-!
# A run of the graphs beside one of the text

Outside of the functions of the program both are one run: the text has the cells of the graphs, but for what belongs to a function of the program alone (`isOwn`), and below its activations are
those of the functions that wait (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

/-- Objects are elsewhere, and some cells keep fields to themselves. Nothing else is unknown. -/
structure Hides {M : Model} (F : Filling M.toSorts) (σ : M.Store) : Prop where
  unknown : ∀ r, F.unknown r = none
  marks : ∀ r, F.marks r = none
  unsaid : ∀ r s, F.unsaid r s = false
  shared : ∀ r, F.shared r = false
  stays : ∀ r, F.stays r = false
  both : F.both = false
  /-- Only what belongs to a function of the program does that. -/
  own : ∀ r, F.secret r = true → isOwn σ r = true

section
variable {M : Model} {F : Filling M.toSorts} {σ : M.Store}

theorem Hides.knows (h : Hides F σ) : F.Knows (keeping σ) where
  known r _ := h.unknown r
  has _ _ e := by cases e
  made _ _ _ _ e := by cases e
  marks r := h.marks r
  unsaid r s e := by rw [h.unsaid] at e; cases e
  shared r e := by rw [h.shared] at e; cases e
  stays r e := by rw [h.stays] at e; cases e
  secret r e := h.own r e
  both e := by rw [h.both] at e; cases e

theorem Hides.later (h : Hides F σ) {σ' : M.Store} (k : ∀ r, isOwn σ r = true → isOwn σ' r = true) : Hides F σ' := { h with own := fun r e => k r (h.own r e) }

end

/-- The activations settle the same questions wherever the objects are. -/
theorem isSettled_moves {M : Model} {H H' : HostOps M} {P : Machine.Program} {F : Filling M.toSorts} {c : Config M H} {d : Config M H'} (h : d.frames = c.frames.map F.frame) :
    isSettled P d = isSettled P c := by
  have sort : ∀ fs : List (Frame M.toSorts), hasSort (fs.map F.frame) = hasSort fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f with
      | resumed => exact ih
      | alg a pc L d => cases fs with
        | nil => rfl
        | cons g fs => cases g with
          | resumed => exact ih
          | alg b pc' L' d' => exact congrArg (Nat.beq a n%"SortIndexedProperties" || ·) ih
  have all (fs : List (Frame M.toSorts)) (q : Asked) : settles (fs.map F.frame) q = settles fs q := by
    cases q with
    | sorted | copied => exact sort fs
    | _ => rfl
  unfold isSettled
  congr 1
  funext q
  rw [Exact.nextAsks_under h q, h, ← List.map_drop, all]

namespace Setting

variable {S : Setting} {F : Filling S.M.toSorts} {HR : Nat → Nat → S.H.State → S.H.State → Prop}

/-- What the text does at a step outside that the graph does, too. `c` has the activations outside, and `t` the same ones in the text. Below them are those of the instruction here, and `below`
there. When they are done, each of the two gets their value. -/
inductive Beside (F : Filling S.M.toSorts) (HR : Nat → Nat → S.H.State → S.H.State → Prop) (here : List (Frame S.M.toSorts)) (to : Nat) (below : List (Frame S.M.toSorts)) (to' : Nat) :
    Comes S.M S.H → StepResult S.M S.H → Prop where
  | next {d t : Config S.M S.H} (h : Under F (S.moved F) HR d t) (hd : returnsTo t.frames 0 = to') : Beside F HR here to below to' (.next (d.over here)) (.next (t.over below))
  | needs {k : S.H.Choice → Option (Config S.M S.H)} {t : Config S.M S.H} {l : S.H.Choice → Option (Config S.M S.H)}
      (h : ∀ x, (k x = none ∧ l x = none) ∨ ∃ d t', k x = some (d.over here) ∧ l x = some (t'.over below) ∧ Under F (S.moved F) HR d t' ∧ returnsTo t'.frames 0 = to') :
      Beside F HR here to below to' (.needs k) (.needs t l)
  | ends {v : Value S.M} {d t : Config S.M S.H} (h : ∀ fs, Under F (S.moved F) HR { d with frames := fs } { t with frames := fs.map F.frame }) :
      Beside F HR here to below to' (ofStep (returnValue to here d.context d.agent d.host d.steps v d.store)) (returnValue to' below t.context t.agent t.host t.steps (F.val v) t.store)

/-- spec 002 FR3: where the graph goes on outside of the functions, a text that has the same activations outside does the same, whatever waits below these in either run, as long as it's calm
(`isCalm`). -/
theorem outside {c t : Config S.M S.H} (hF : Hides F c.store) (host : HostGoes S.H S.H (fun _ _ => Eq) F (S.moved F) HR) (lasts : Facts.GoesOn HR)
    (ht : Under F (S.moved F) HR (outer c) t) (hc : goOn (keeping c.store) S.P c ≠ .stops) {below : List (Frame S.M.toSorts)} (calm : isCalm below = true) :
    Beside F HR (inner c) (returnsTo (outer c).frames 0) below (returnsTo t.frames 0) (goOn (keeping c.store) S.P c) (Machine.step S.P S.H (t.over below)) := by
  unfold goOn at hc ⊢
  cases hf : isFull c || !isSettled S.P (outer c) || !isCalm (inner c) with
  | true => rw [hf] at hc; exact absurd rfl hc
  | false =>
  rw [hf] at hc
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
  simp only at hc ⊢
  have goes := step_goes S.P (S.fills F) hF.knows host lasts ht fun e => by rw [hF.both] at e; cases e
  have settled : isSettled S.P t = true := by rw [isSettled_moves ht.frames]; exact hf.1.2
  have over := step_seen (below := below) (.refl S.P) (c := t) (returnsTo t.frames 0) (settled_sees calm settled)
  rw [t.onto_over] at over
  cases hx : (keeping c.store).step S.P S.H (outer c) with
  | next x =>
    obtain ⟨t', e, hu⟩ := goes.next _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | next hd => rw [← hd, Config.onto_over]; exact .next hu rfl
  | done v x =>
    obtain ⟨t', e, hu⟩ := goes.done _ _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | done => exact .ends fun fs => ⟨rfl, hu.context, hu.agent, hu.store, hu.host⟩
  | needs x k =>
    obtain ⟨t', l, e, hu, hk⟩ := goes.needs _ _ hx
    rw [e] at over
    generalize Machine.step S.P S.H (t.over below) = y at over ⊢
    cases over with
    | needs h hd =>
      refine .needs fun ch => ?_
      rcases hk ch ch rfl with ⟨h₁, h₂⟩ | ⟨d, t'', h₁, h₂, hu'⟩
      · exact .inl ⟨by rw [h₁]; rfl, by rw [h, h₂]; rfl⟩
      · exact .inr ⟨d, t'', by rw [h₁]; rfl, by rw [h, h₂, Option.map_some, ← hd ch t'' h₂, Config.onto_over], hu', hd ch t'' h₂⟩
  | stop => rw [hx] at hc; exact absurd rfl hc

/-- The activations above those of the instruction are the ones outside, when all of them are. -/
theorem outer_of {c d : Config S.M S.H} (h : d.frames.all isOutside = true) : outer (d.over (inner c)) = d ∧ inner (d.over (inner c)) = inner c := by
  have out : ∀ f ∈ d.frames, isOutside f = true := fun f hf => List.all_eq_true.1 h f hf
  have stop : (inner c).takeWhile isOutside = [] ∧ (inner c).dropWhile isOutside = inner c := by
    unfold inner
    induction c.frames with
    | nil => exact ⟨rfl, rfl⟩
    | cons f fs ih =>
      cases hf : isOutside f with
      | true => rw [List.dropWhile_cons_of_pos hf]; exact ih
      | false =>
        have no : ¬isOutside f = true := by rw [hf]; exact Bool.false_ne_true
        rw [List.dropWhile_cons_of_neg no, List.takeWhile_cons_of_neg no, List.dropWhile_cons_of_neg no]
        exact ⟨rfl, rfl⟩
  constructor
  · show ({ d with frames := (d.frames ++ inner c).takeWhile isOutside } : Config S.M S.H) = d
    rw [List.takeWhile_append_of_pos out, stop.1, List.append_nil]
  · show (d.frames ++ inner c).dropWhile isOutside = inner c
    rw [List.dropWhile_append_of_pos out, stop.2]

theorem deliver_length {M : Model} : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat} {v : Value M}, deliver fs d v = some gs → gs.length ≤ fs.length
  | [], _, _, _, h => by cases h
  | .alg .. :: _, _, _, _, h => by cases h; exact Nat.le_refl _
  | .resumed _ _ :: _, _, _, _, h => Nat.le_succ_of_le (deliver_length h)

variable (S) in
/-- The graph goes some steps outside of the functions, above the same activations of its instruction, and something outside still runs after each. So does what belongs to a function belong to
it. -/
inductive Walks : Config S.M S.H → Config S.M S.H → Prop where
  | here {c} : Walks c c
  | next {c d e : Config S.M S.H} (h : goOn (keeping c.store) S.P c = .next (d.over (inner c))) (more : d.frames ≠ []) (out : d.frames.all isOutside = true) (own : ∀ r, isOwn c.store r = true → isOwn d.store r = true)
      (hr : Walks (d.over (inner c)) e) : Walks c e

/-- spec 002 FR3: as far as the graph goes outside of the functions, a text that has the same activations outside comes, too. -/
theorem walks_beside (host : HostGoes S.H S.H (fun _ _ => Eq) F (S.moved F) HR) (lasts : Facts.GoesOn HR) {below : List (Frame S.M.toSorts)} (calm : isCalm below = true)
    {c e : Config S.M S.H} (h : S.Walks c e) : ∀ {t : Config S.M S.H}, Hides F c.store → Under F (S.moved F) HR (outer c) t →
    ∃ t', Facts.Comes S.P S.H (t.over below) (t'.over below) ∧ Hides F e.store ∧ Under F (S.moved F) HR (outer e) t' ∧ returnsTo t'.frames 0 = returnsTo t.frames 0 ∧ inner e = inner c := by
  induction h with
  | here => exact fun hF ht => ⟨_, .here, hF, ht, rfl, rfl⟩
  | @next c d e h more out own _ ih =>
    intro t hF ht
    have := outside hF host lasts ht (by rw [h]; exact nofun) calm
    obtain ⟨ho, hi⟩ := outer_of (c := c) out
    rw [h] at this
    generalize hs : Machine.step S.P S.H (t.over below) = y at this
    generalize hg : (Progress.next (d.over (inner c)) : Comes S.M S.H) = g at this
    cases this with
    | @next d' t₁ hu hd =>
      have same : d' = d := by
        have e : d'.over (inner c) = d.over (inner c) := (Progress.next.inj hg).symm
        have frames : d'.frames ++ inner c = d.frames ++ inner c := congrArg Config.frames e
        obtain ⟨fs, cx, ag, σ, s, k⟩ := d'
        obtain ⟨gs, cx', ag', σ', s', k'⟩ := d
        obtain rfl := List.append_cancel_right frames
        cases e; rfl
      subst same
      obtain ⟨t', hr, hF', hu', hd', hi'⟩ := ih (hF.later own) (by rw [ho]; exact hu)
      exact ⟨t', .next hs hr, hF', hu', hd'.trans hd, hi'.trans hi⟩
    | needs => cases hg
    | @ends v d' t₁ hu =>
      -- then nothing outside would run any more
      unfold returnValue at hg
      split at hg
      · next gs hd =>
        have frames : d.frames ++ inner c = gs := congrArg Config.frames (Progress.next.inj hg)
        have := deliver_length hd
        rw [← frames, List.length_append] at this
        exact absurd (List.length_eq_zero_iff.1 (by omega)) more
      · cases hg

end Setting

end ReactCompiler.Code
