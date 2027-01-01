import ReactCompiler.Follow

/-!
# When a new function goes along with an old one

`Follows` is for passes that run the same instructions in the same worlds. Here the two may differ in more: one of them can have an instruction that the other one doesn't have, or another
one that does the same, or one that never throws and has lost its handler for that; and there can be garbage in the one world that isn't in the other one.

`Simulates` says it of two functions, by what they do at a place and in a world. `Simulates.covers` is about whole programs, in which objects are reused. What a reuse in the new program is
in the old one is up to the likeness, and `Recalls` says what it has to do for that. Without objects nothing is reused, and that gives `Simulates.same`.
-/

namespace ReactCompiler

variable {M : Meaning}

/-! ## States that go together -/

/-- As `Covers.of_states`, when how long the second one can go on belongs to the pair of states. -/
theorem Covers.of_ranks {L : Likeness M} {g : M.Going} {A B : Runs M} {α : Type} {less : α → α → Prop} (wf : WellFounded less) (At : α → A.State → B.State → Prop)
    (start : ∃ r, At r (A.start g) (B.start g))
    (next : ∀ {r a b b'}, At r a b → B.next b b' → (∃ a' r', A.Plus a a' ∧ At r' a' b') ∨ (∃ r', less r' r ∧ At r' a b') ∨ A.MayStop a)
    (shows : ∀ {r a b s}, At r a b → B.Shows b s → (∃ a' m s', A.Star a a' ∧ A.Shows a' s' ∧ L.Sees m s' s) ∨ A.MayStop a)
    (gets : ∀ {r a b h x b'}, At r a b → B.waits b h → B.gets b x b' →
      (∃ a₁ g' m a' r', A.Star a a₁ ∧ A.waits a₁ g' ∧ L.asks m g' h ∧ A.gets a₁ x a' ∧ At r' a' b') ∨ A.MayStop a)
    (stops : ∀ {r a b}, At r a b → B.stops b → A.MayStop a) : Covers L g A B := by
  have unknown {t t' a} (ht : Heard L t' t) (ha : A.To (A.start g) t' a) (hs : A.MayStop a) : A.Unknown L g t := by
    obtain ⟨u, hu, hs⟩ := hs
    exact ⟨t, [], t', u, (List.append_nil t).symm, ht, by simpa using ha.trans hu.to, hs⟩
  -- along a run of the second one
  have along : ∀ {b t b'}, B.To b t b' → ∀ {r t₀ t₀' a}, Heard L t₀' t₀ → A.To (A.start g) t₀' a → At r a b →
      (∃ r' t' a', Heard L t' (t₀ ++ t) ∧ A.To (A.start g) t' a' ∧ At r' a' b') ∨ A.Unknown L g (t₀ ++ t) := by
    intro b t b' h
    induction h with
    | here => intro r t₀ t₀' a ht ha hab; exact .inl ⟨r, t₀', a, by simpa using ht, ha, hab⟩
    | @next s s' t u h _ ih =>
      intro r t₀ t₀' a ht ha hab
      rcases next hab h with ⟨a', _, hp, hab'⟩ | ⟨_, _, hab'⟩ | hs
      · exact ih ht (by simpa using ha.trans hp.star.to) hab'
      · exact ih ht ha hab'
      · exact .inr ((unknown ht ha hs).more t)
    | @gets s h x s' t u hw hg _ ih =>
      intro r t₀ t₀' a ht ha hab
      rcases gets hab hw hg with ⟨a₁, g', m, a', _, hr, hw', hm, hg', hab'⟩ | hs
      · have := ih (t₀ := t₀ ++ [(h, x)]) (t₀' := t₀' ++ [(g', x)]) (Pairs.append ht (.cons ⟨⟨m, hm⟩, rfl⟩ .nil)) (ha.trans (by simpa using hr.to.trans (.gets hw' hg' .here))) hab'
        simpa using this
      · exact .inr ((unknown ht ha hs).more _)
  have along {t b} (h : B.To (B.start g) t b) : (∃ r t' a, Heard L t' t ∧ A.To (A.start g) t' a ∧ At r a b) ∨ A.Unknown L g t := along h .nil .here start.choose_spec
  refine ⟨fun h hs => ?_, fun h hf => ?_, fun h hs => ?_⟩
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · rcases shows hab hs with ⟨a', m, s', hr, hs', hm⟩ | hs
      · exact .inl ⟨t', a', m, s', ht, by simpa using ha.trans hr.to, hs', hm⟩
      · exact .inr (unknown ht ha hs)
    · exact .inr hu
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · obtain ⟨f, rfl, hf⟩ := hf
      by_cases hs : ∃ a', A.Star a a' ∧ A.MayStop a'
      · obtain ⟨a', hr, hs⟩ := hs
        exact .inr (unknown ht ha (hr.mayStop hs))
      · refine .inl ⟨t', a, ht, ha, .of_states (S := fun x => A.Star a x ∧ ∃ n r, At r x (f n)) ?_ ⟨.here, 0, r, hab⟩⟩
        rintro x ⟨hr, n, r, hx⟩
        have : ∀ r n, At r x (f n) → ∃ y, A.Plus x y ∧ A.Star a y ∧ ∃ n r, At r y (f n) := by
          intro r
          induction r using wf.induction with
          | _ r ih =>
            intro n hx
            rcases next hx (hf n) with ⟨y, _, hp, hy⟩ | ⟨r', hl, hy⟩ | hs'
            · exact ⟨y, hp, hr.trans hp.star, n + 1, _, hy⟩
            · exact ih r' hl (n + 1) hy
            · exact absurd ⟨x, hr, hs'⟩ hs
        exact this r n hx
    · exact .inr hu
  · rcases along h with ⟨r, t', a, ht, ha, hab⟩ | hu
    · exact unknown ht ha (stops hab hs)
    · exact hu

/-! ## What both remember of their objects -/

section
variable {mem : Memory M}

/-- What stands for something else is the same in both worlds. -/
def Past.Keeps (o : Past mem) (u u' : M.World) : Prop := ∀ r, o.kept r → mem.cell u' r = mem.cell u r

theorem Past.Keeps.refl (o : Past mem) (u : M.World) : o.Keeps u u := fun _ _ => rfl

/-- A call begins. -/
def Past.called (o : Past mem) (w : M.World) : Past mem := { o with calls := ⟨w, fun _ => False⟩ :: o.calls }

/-- The innermost call, which is one of `f`, has ended. -/
def Past.returned (o : Past mem) (f : M.Fn) (w : M.World) : Past mem := match o.calls with
  | [] => o
  | c :: calls => { o with calls, made := fun h r => o.made h r ∨ h = f ∧ mem.cell c.began r = .none ∧ mem.cell w r ≠ .none }

end

section
variable (L : Likeness M) (mem : Memory M)

/-- What is alike by `m` is alike by `n` after these objects were replaced, `s` in the first one and `t` in the second one. -/
structure Swaps (m n : L.Match) (s t : mem.Ref → mem.Ref) : Prop where
  value : ∀ {v w}, L.value m v w → L.value n (mem.onValue s v) (mem.onValue t w)
  waiting : ∀ {g h}, L.waiting m g h → L.waiting n (mem.onWaiting s g) (mem.onWaiting t h)

/-- What one step of two instructions that are alike comes to. The first one leaves what stands for something else as it is when the second one does. -/
inductive RecallsStep (World : L.Match → M.World → M.World → Past mem → Past mem → Prop) (Going : L.Match → M.Going → M.Going → Past mem → Past mem → Prop)
    (m : L.Match) (g h : M.Going) (o o' : Past mem) : Progress M.Going M.Value M.World M.Choice M.Fn → Progress M.Going M.Value M.World M.Choice M.Fn → Prop where
  | next {g' h'} (hk : o'.Keeps (mem.world h) (mem.world h') → ∃ n, L.later m n ∧ Going n g' h' o o' ∧ o.Keeps (mem.world g) (mem.world g')) :
      RecallsStep World Going m g h o o' (.next g') (.next h')
  | needs {k l} (hk : ∀ x, (k x = none ∧ l x = none) ∨ ∃ g' h', k x = some g' ∧ l x = some h' ∧
      (o'.Keeps (mem.world h) (mem.world h') → ∃ n, L.later m n ∧ Going n g' h' o o' ∧ o.Keeps (mem.world g) (mem.world g'))) :
      RecallsStep World Going m g h o o' (.needs k) (.needs l)
  | calls {f vs ws u w} (hk : o'.Keeps (mem.world h) w → ∃ n, L.later m n ∧ Pairs (L.value n) vs ws ∧ L.waiting n g h ∧ World n u w (o.called u) (o'.called w) ∧ o.Keeps (mem.world g) u) :
      RecallsStep World Going m g h o o' (.calls f vs u) (.calls f ws w)
  | ends {d e u w} (hk : o'.Keeps (mem.world h) w → ∃ n, L.later m n ∧ End.Alike (L.value n) d e ∧ World n u w o o' ∧ o.Keeps (mem.world g) u) :
      RecallsStep World Going m g h o o' (.ends d u) (.ends e w)
  | stops {p} : RecallsStep World Going m g h o o' .stops p

/-- Two runs in worlds that are alike, and what each of them remembers of its objects. `World` and `Going` say that all of that goes together. Then it still does after a step, and what is
replaced in the second run can be replaced in the first one. -/
structure Recalls where
  World : L.Match → M.World → M.World → Past mem → Past mem → Prop
  /-- The same for two instructions on their way. -/
  Going : L.Match → M.Going → M.Going → Past mem → Past mem → Prop
  world : ∀ {m u w o o'}, World m u w o o' → L.world m u w
  going : ∀ {m g h o o'}, Going m g h o o' → L.going m g h
  first : ∀ g, ∃ m, Going m g g (.none mem) (.none mem)
  start : ∀ {m u w o o' vs ws} (op : M.Op), World m u w o o' → Pairs (L.value m) vs ws → Going m (M.start op vs u) (M.start op ws w) o o'
  back : ∀ {m u w o o' g h d e}, World m u w o o' → L.waiting m g h → End.Alike (L.value m) d e → Going m (M.back g d u) (M.back h e w) o o'
  step : ∀ {m g h o o'}, Going m g h o o' → RecallsStep L mem World Going m g h o o' (M.step g) (M.step h)
  returned : ∀ {m u w o o'} (f : M.Fn), World m u w o o' → World m u w (o.returned f u) (o'.returned f w)
  replaces : ∀ {m u w o o' f t c calls w'}, World m u w o o' → o'.calls = c :: calls → o'.Replaces t c f w w' →
    ∃ n s c' calls' u', o.calls = c' :: calls' ∧ o.Replaces s c' f u u' ∧ World n u' w' (o.with s c' calls') (o'.with t c calls) ∧ Swaps L mem m n s t
  /-- An instruction begins and goes on in the world that it gets. -/
  start_keeps : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u))
  back_keeps : ∀ {o : Past mem} {g e u}, o.Keeps u (mem.world (M.back g e u))

end

/-! ## One function at a time -/

/-- An instruction comes to another one by itself: without anything from outside, and without a call. -/
inductive Nexts : Nat → M.Going → M.Going → Prop where
  | here {g} : Nexts 0 g g
  | next {n g g' h} (hs : M.step g = .next g') (hr : Nexts n g' h) : Nexts (n + 1) g h

/-- An instruction never throws, and has nothing to do with others. -/
inductive ByItself : M.Going → Prop where
  | stops {g} (hs : M.step g = .stops) : ByItself g
  | next {g g'} (hs : M.step g = .next g') (hr : ByItself g') : ByItself g
  | ends {g v w} (hs : M.step g = .ends (.value v) w) : ByItself g

section
variable {mem : Memory M}

/-- As `Nexts`, and what stands for something else stays as it is. -/
inductive Path (o : Past mem) : M.Going → M.Going → Prop where
  | here {g} : Path o g g
  | next {g g' h} (hs : M.step g = .next g') (hk : o.Keeps (mem.world g) (mem.world g')) (hr : Path o g' h) : Path o g h

variable {F : Form M}

/-- A function goes on by itself: without an instruction, or with one that comes to a value by itself. -/
inductive Moves (a : F.Body) (o : Past mem) : Nat → F.Place → M.World → F.Place → M.World → Prop where
  | here {p u} : Moves a o 0 p u p u
  | goes {n p p' p'' u u''} (ht : F.turn a p = .goes p') (hr : Moves a o n p' u p'' u'') : Moves a o (n + 1) p u p'' u''
  | runs {n p p'' op vs g v u u' u''} (ht : F.turn a p = .runs op vs) (hp : Path o (M.start op vs u) g) (hs : M.step g = .ends (.value v) u') (hk : o.Keeps (mem.world g) u')
      (hr : Moves a o n (F.after a p (.value v)) u' p'' u'') : Moves a o (n + 1) p u p'' u''

/-- Nothing is known of what comes next, or after an instruction has gone on by itself. -/
def Halts (a : F.Body) (o : Past mem) (p : F.Place) (u : M.World) : Prop :=
  F.turn a p = .stops ∨ ∃ op vs g, F.turn a p = .runs op vs ∧ Path o (M.start op vs u) g ∧ M.step g = .stops

theorem Moves.trans {a : F.Body} {o : Past mem} {n k : Nat} {p p' p'' : F.Place} {u u' u'' : M.World} (h : Moves a o n p u p' u') (h' : Moves a o k p' u' p'' u'') :
    Moves a o (n + k) p u p'' u'' := by
  induction h with
  | here => rw [Nat.zero_add]; exact h'
  | goes ht _ ih => rw [Nat.add_right_comm]; exact .goes ht (ih h')
  | runs ht hp hs hk _ ih => rw [Nat.add_right_comm]; exact .runs ht hp hs hk (ih h')

end

/-- How the old function `a` at `p` answers what the new one `b` at `q` does next. First it goes on by itself, as far as it has to. -/
inductive Answers {L : Likeness M} {mem : Memory M} (K : Recalls L mem) {F G : Form M} (a : F.Body) (b : G.Body) (At : L.Match → Nat → F.Place → G.Place → Prop)
    (Waits : L.Match → Bool → F.Place → G.Place → Prop) (m : L.Match) (r : Nat) (p : F.Place) (u : M.World) (q : G.Place) (w : M.World) (o o' : Past mem) : Prop where
  /-- Nothing is known of the old one, and so nothing is claimed. -/
  | stops {n p' u'} (hm : Moves a o n p u p' u') (hs : Halts a o p' u')
  /-- The old one has to do something, too, or the number gets smaller. -/
  | goes {n m' r' p' u' q'} (ht : G.turn b q = .goes q') (hm : Moves a o n p u p' u') (hn : 0 < n ∨ r' < r) (hl : L.later m m') (hw : K.World m' u' w o o') (hr : At m' r' p' q')
  /-- The new one runs an instruction by itself. -/
  | alone {n m' r' p' u' op ws k h v w'} (ht : G.turn b q = .runs op ws) (hh : Nexts k (M.start op ws w) h) (hs : M.step h = .ends (.value v) w') (hm : Moves a o n p u p' u')
      (hn : 0 < n ∨ r' < r) (hl : L.later m m') (hw : K.World m' u' w' o o') (hr : At m' r' p' (G.after b q (.value v)))
  /-- Both run an instruction. They go along with each other, after some steps by themselves. -/
  | runs {n m' p' u' op vs op' ws g k h calm} (ht : G.turn b q = .runs op' ws) (hm : Moves a o n p u p' u') (ht' : F.turn a p' = .runs op vs) (hp : Path o (M.start op vs u') g)
      (hh : Nexts k (M.start op' ws w) h) (hl : L.later m m') (hg : K.Going m' g h o o') (hc : calm = true → ByItself g) (hr : Waits m' calm p' q)
  | ends {n m' p' u' d e} (ht : G.turn b q = .ends e) (hm : Moves a o n p u p' u') (ht' : F.turn a p' = .ends d) (hl : L.later m m') (hw : K.World m' u' w o o')
      (he : End.Alike (L.value m') d e)

theorem ByItself.path {mem : Memory M} {o : Past mem} {g g' : M.Going} (h : ByItself g) (hp : Path o g g') : ByItself g' := by
  induction hp with
  | here => exact h
  | next hs _ _ ih =>
    cases h with
    | stops h => rw [h] at hs; cases hs
    | next h hr => rw [h] at hs; cases hs; exact ih hr
    | ends h => rw [h] at hs; cases hs

section
variable {L : Likeness M} {mem : Memory M} {K : Recalls L mem} {m : L.Match}

/-- The old function does something first. -/
theorem Answers.before {P' Q' : Form M} {a : P'.Body} {b : Q'.Body} {At Waits} {n r r' : Nat} {m' : L.Match} {p p' : P'.Place} {u u' w : M.World} {q : Q'.Place} {o o' : Past mem}
    (hL : L.Lawful) (hm : Moves a o (n + 1) p u p' u') (hl : L.later m m') (h : Answers K a b At Waits m' r p' u' q w o o') : Answers K a b At Waits m r' p u q w o o' := by
  cases h with
  | stops hm' hs => exact .stops (hm.trans hm') hs
  | goes ht hm' _ hl' hw hr => exact .goes ht (hm.trans hm') (.inl (by omega)) (hL.trans hl hl') hw hr
  | alone ht hh hs hm' _ hl' hw hr => exact .alone ht hh hs (hm.trans hm') (.inl (by omega)) (hL.trans hl hl') hw hr
  | runs ht hm' ht' hp hh hl' hg hc hr => exact .runs ht (hm.trans hm') ht' hp hh (hL.trans hl hl') hg hc hr
  | ends ht hm' ht' hl' hw he => exact .ends ht (hm.trans hm') ht' (hL.trans hl hl') hw he

theorem Answers.mono {P' Q' : Form M} {a : P'.Body} {b : Q'.Body} {At Waits} {r r' : Nat} {p : P'.Place} {u w : M.World} {q : Q'.Place} {o o' : Past mem} (hr : r ≤ r')
    (h : Answers K a b At Waits m r p u q w o o') : Answers K a b At Waits m r' p u q w o o' := by
  cases h with
  | stops hm hs => exact .stops hm hs
  | goes ht hm hn hl hw hr => exact .goes ht hm (by omega) hl hw hr
  | alone ht hh hs hm hn hl hw hr => exact .alone ht hh hs hm (by omega) hl hw hr
  | runs ht hm ht' hp hh hl hg hc hr => exact .runs ht hm ht' hp hh hl hg hc hr
  | ends ht hm ht' hl hw he => exact .ends ht hm ht' hl hw he

end

/-- The new function `b` does what the old one `a` does. `At` says which places belong together, and `Waits` the same when both wait for an instruction, one that never throws if it says so.
The number says how long `b` can go on while `a` stays where it is. -/
structure Simulates {L : Likeness M} {mem : Memory M} (K : Recalls L mem) {F G : Form M} (a : F.Body) (b : G.Body) where
  At : L.Match → Nat → F.Place → G.Place → Prop
  Waits : L.Match → Bool → F.Place → G.Place → Prop
  enter : ∀ {m vs ws}, Pairs (L.value m) vs ws → ∃ r, At m r (F.enter a vs) (G.enter b ws)
  after : ∀ {m calm p q d e}, Waits m calm p q → End.Alike (L.value m) d e → (calm = true → ∃ v, d = .value v) → ∃ r, At m r (F.after a p d) (G.after b q e)
  later : ∀ {m n calm p q}, Waits m calm p q → L.later m n → Waits n calm p q
  /-- It stays so when objects are replaced. -/
  swaps : ∀ {m n s t r p q}, At m r p q → Swaps L mem m n s t → At n r (F.map (mem.onValue s) p) (G.map (mem.onValue t) q)
  swapsWaiting : ∀ {m n s t calm p q}, Waits m calm p q → Swaps L mem m n s t → Waits n calm (F.map (mem.onValue s) p) (G.map (mem.onValue t) q)
  turn : ∀ {m r p q u w o o'}, At m r p q → K.World m u w o o' → Answers K a b At Waits m r p u q w o o'

/-! ## Whole programs -/

namespace Simulates

variable {L : Likeness M} {mem : Memory M} {K : Recalls L mem} {F G : Form M} {P : Program F} {Q : Program G} (sims : ∀ f, Simulates K (P f) (Q f))

/-- What waits below belongs together. `calm` says that what is above never throws. -/
inductive Below (m : L.Match) : Bool → List (Layer F) → List (Layer G) → Prop where
  | nil {calm} : Below m calm [] []
  | function {calm f p q b b'} (hw : (sims f).Waits m calm p q) (hb : Below m false b b') : Below m calm (.function f p :: b) (.function f q :: b')
  | instr {calm g h b b'} (hg : L.waiting m g h) (hb : Below m false b b') : Below m calm (.instr g :: b) (.instr h :: b')

/-- The states of two runs that belong together. -/
inductive Together : Nat × Nat → Conf F × Past mem → Conf G × Past mem → Prop where
  | function {m r f p q u w b b' o o'} (hr : (sims f).At m r p q) (hw : K.World m u w o o') (hb : Below sims m false b b') :
      Together (r, 0) (⟨.function f p u, b⟩, o) (⟨.function f q w, b'⟩, o')
  | instr {m r calm g h b b' o o'} (hg : K.Going m g h o o') (hc : calm = true → ByItself g) (hb : Below sims m calm b b') : Together r (⟨.instr g, b⟩, o) (⟨.instr h, b'⟩, o')
  /-- The second one is on its way by itself. -/
  | soon {r k a h b d o'} (hs : step Q ⟨.instr h, b⟩ = .next d) (hc : ∀ f vs w, M.step h ≠ .calls f vs w) (hr : Together (r, k) a (d, o')) :
      Together (r, k + 1) a (⟨.instr h, b⟩, o')

variable {sims}

theorem Below.later {m n : L.Match} {calm : Bool} {b : List (Layer F)} {b' : List (Layer G)} (hL : L.Lawful) (h : Below sims m calm b b') (hm : L.later m n) :
    Below sims n calm b b' := by
  induction h with
  | nil => exact .nil
  | function hw _ ih => exact .function ((sims _).later hw hm) ih
  | instr hg _ ih => exact .instr (hL.waiting_later hm hg) ih

theorem Below.swaps {m n : L.Match} {s t : mem.Ref → mem.Ref} {calm : Bool} {b : List (Layer F)} {b' : List (Layer G)} (h : Below sims m calm b b') (hs : Swaps L mem m n s t) :
    Below sims n calm (b.map (·.on mem s)) (b'.map (·.on mem t)) := by
  induction h with
  | nil => exact .nil
  | function hw _ ih => exact .function ((sims _).swapsWaiting hw hs) ih
  | instr hg _ ih => exact .instr (hs.waiting hg) ih

end Simulates

/-! ### Steps of a run with reuse -/

section
variable {mem : Memory M} {F : Form M} {P : Program F}

theorem Runs.Star.cases {R : Runs M} {s t : R.State} (h : R.Star s t) : s = t ∨ R.Plus s t := by
  cases h with
  | here => exact .inl rfl
  | next h hr => exact .inr ⟨_, h, hr⟩

theorem Runs.Star.map {R S : Runs M} (f : R.State → S.State) (hf : ∀ s t, R.next s t → S.next (f s) (f t)) {s t : R.State} (h : R.Star s t) : S.Star (f s) (f t) := by
  induction h with
  | here => exact .here
  | next h _ ih => exact .next (hf _ _ h) ih

/-- A step in which nothing is replaced. -/
theorem reusing_next {c c' : Conf F} {o o' : Past mem} (hs : step P c = .next c') (hk : o.Keeps (c.world mem) (c'.world mem)) (ho : o' = o.after P c) :
    (reusing mem P).next (c, o) (c', o') := ⟨(c, o), .nothing, hs, hk, ho⟩

theorem after_function {f : M.Fn} {p : F.Place} {u : M.World} {b : List (Layer F)} {o : Past mem} (h : ∀ e, F.turn (P f) p ≠ .ends e) : o.after P ⟨.function f p u, b⟩ = o := by
  simp only [Past.after]
  split
  · rename_i e _ _ ht _; exact absurd ht (h e)
  · rfl

theorem after_ends {f : M.Fn} {p : F.Place} {u : M.World} {b : List (Layer F)} {o : Past mem} {e : End M.Value} (h : F.turn (P f) p = .ends e) :
    o.after P ⟨.function f p u, b⟩ = o.returned f u := by
  simp only [Past.after, h, Past.returned]
  cases o.calls <;> rfl

theorem after_instr {g : M.Going} {b : List (Layer F)} {o : Past mem} (h : ∀ f vs w, M.step g ≠ .calls f vs w) : o.after P ⟨.instr g, b⟩ = o := by
  unfold Past.after
  dsimp only
  split
  · rename_i hs; exact absurd hs (h _ _ _)
  · rfl

theorem after_calls {g : M.Going} {b : List (Layer F)} {o : Past mem} {f vs w} (h : M.step g = .calls f vs w) : o.after P ⟨.instr g, b⟩ = o.called w := by
  simp only [Past.after, h, Past.called]

/-- An instruction goes on by itself. -/
theorem Path.star {o : Past mem} {g g' : M.Going} (h : Path o g g') (b : List (Layer F)) : (reusing mem P).Star (⟨.instr g, b⟩, o) (⟨.instr g', b⟩, o) := by
  induction h with
  | here => exact .here
  | @next g g' _ hs hk _ ih =>
    exact .next (reusing_next (c := ⟨.instr g, b⟩) (c' := ⟨.instr g', b⟩) (by simp only [step, hs]) hk (after_instr (by simp [hs])).symm) ih

/-- The old function goes on by itself. -/
theorem Moves.star (hk : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u))) {f : M.Fn} {o : Past mem} {n : Nat} {p p' : F.Place} {u u' : M.World}
    (h : Moves (P f) o n p u p' u') (b : List (Layer F)) :
    (reusing mem P).Star (⟨.function f p u, b⟩, o) (⟨.function f p' u', b⟩, o) ∧ (0 < n → (reusing mem P).Plus (⟨.function f p u, b⟩, o) (⟨.function f p' u', b⟩, o)) := by
  induction h with
  | here => exact ⟨.here, nofun⟩
  | @goes n p p' p'' u u'' ht _ ih =>
    have : (reusing mem P).next (⟨.function f p u, b⟩, o) (⟨.function f p' u, b⟩, o) :=
      reusing_next (by simp only [step, ht]) (.refl _ _) (after_function (by simp [ht])).symm
    exact ⟨.next this ih.1, fun _ => ⟨_, this, ih.1⟩⟩
  | @runs n p p'' op vs g v u u' u'' ht hp hs hk' _ ih =>
    have first : (reusing mem P).next (⟨.function f p u, b⟩, o) (⟨.instr (M.start op vs u), .function f p :: b⟩, o) :=
      reusing_next (by simp only [step, ht]) hk (after_function (by simp [ht])).symm
    have last : (reusing mem P).next (⟨.instr g, .function f p :: b⟩, o) (⟨.function f (F.after (P f) p (.value v)) u', b⟩, o) :=
      reusing_next (by simp only [step, hs, goesBack]) hk' (after_instr (by simp [hs])).symm
    have rest := (hp.star (P := P) (.function f p :: b)).trans (.next last ih.1)
    exact ⟨.next first rest, fun _ => ⟨_, first, rest⟩⟩

theorem Halts.mayStop (hk : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u))) {f : M.Fn} {o : Past mem} {p : F.Place} {u : M.World} (h : Halts (P f) o p u)
    (b : List (Layer F)) : (reusing mem P).MayStop (⟨.function f p u, b⟩, o) := by
  rcases h with ht | ⟨op, vs, g, ht, hp, hs⟩
  · exact ⟨_, .here, _, .nothing, by simp only [step, ht]⟩
  · refine ⟨(⟨.instr g, .function f p :: b⟩, o), .next (reusing_next (by simp only [step, ht]) hk (after_function (by simp [ht])).symm) (hp.star _), _, .nothing, by simp only [step, hs]⟩

theorem Past.Reuses.mayStop {a b : Conf F × Past mem} (h : Past.Reuses a b) (h' : (reusing mem P).MayStop b) : (reusing mem P).MayStop a := by
  obtain ⟨t, hr, hs⟩ := h'
  rcases hr.cases with rfl | hr
  · obtain ⟨d, hd, hs⟩ := hs; exact ⟨a, .here, d, h.trans hd, hs⟩
  · exact ⟨t, (h.plus (P := P) hr).star, hs⟩

theorem Past.Reuses.ends {a b c : Conf F × Past mem} {e : End M.Value} {w : M.World} (h : Past.Reuses a b) (hr : (reusing mem P).Star b c) (he : step P c.1 = .ended e w) :
    ∃ d, (reusing mem P).Star a d ∧ (reusing mem P).ends d e w := by
  rcases hr.cases with rfl | hr
  · exact ⟨a, .here, b, h, he⟩
  · exact ⟨c, (h.plus (P := P) hr).star, c, .nothing, he⟩

/-- Objects are replaced only while a function is running. -/
theorem Past.Reuses.instr {a b : Conf F × Past mem} (h : Past.Reuses a b) {g : M.Going} {l : List (Layer F)} {o : Past mem} (hb : b = (⟨.instr g, l⟩, o)) : a = b := by
  have : ∀ {a b : Conf F × Past mem}, Past.Reuses a b → (∃ f p u l o, a = (⟨.function f p u, l⟩, o)) → ∃ f p u l o, b = (⟨.function f p u, l⟩, o) := by
    intro a b h
    induction h with
    | nothing => exact id
    | objects _ _ _ ih => exact fun _ => ih ⟨_, _, _, _, _, rfl⟩
  cases h with
  | nothing => rfl
  | objects hc hr h =>
    obtain ⟨_, _, _, _, _, hb'⟩ := this (.objects hc hr h) ⟨_, _, _, _, _, rfl⟩
    rw [hb] at hb'
    cases hb'

end

namespace Simulates

variable {L : Likeness M} {mem : Memory M} {K : Recalls L mem} {F G : Form M} {P : Program F} {Q : Program G} {sims : ∀ f, Simulates K (P f) (Q f)}

/-- What is replaced in the second run is replaced in the first one. -/
theorem Together.reuses {r : Nat × Nat} {b d : Conf G × Past mem} (hr : Past.Reuses b d) :
    ∀ {a : Conf F × Past mem}, Together sims r a b → ∃ a', Past.Reuses a a' ∧ Together sims r a' d := by
  induction hr with
  | nothing => exact fun h => ⟨_, .nothing, h⟩
  | objects hc hrep _ ih =>
    intro a h
    cases h with
    | function hr hw hb =>
      obtain ⟨n, s, c', calls', u', hc', hrep', hw', hs⟩ := K.replaces hw hc hrep
      obtain ⟨a', hr', h'⟩ := ih (.function ((sims _).swaps hr hs) hw' (hb.swaps hs))
      exact ⟨a', .objects hc' hrep' hr', h'⟩

theorem Together.path {r j k : Nat} {h h' : M.Going} (hn : Nexts k h h') {a : Conf F × Past mem} {b : List (Layer G)} {o : Past mem} (ht : Together sims (r, j) a (⟨.instr h', b⟩, o)) :
    Together sims (r, j + k) a (⟨.instr h, b⟩, o) := by
  induction hn with
  | here => exact ht
  | next hs _ ih => exact .soon (by simp only [step, hs]) (by simp [hs]) (ih ht)

/-- What is above has ended on both sides, and what is below goes on. -/
theorem Below.back {m : L.Match} {calm : Bool} {b : List (Layer F)} {b' : List (Layer G)} (hb : Below sims m calm b b') {d e : End M.Value} {u w : M.World} {o o' : Past mem}
    (he : End.Alike (L.value m) d e) (hc : calm = true → ∃ v, d = .value v) (hw : K.World m u w o o') :
    (goesBack P d u b = .ended d u ∧ goesBack Q e w b' = .ended e w) ∨
      ∃ c c' r, goesBack P d u b = .next c ∧ goesBack Q e w b' = .next c' ∧ Together sims r (c, o) (c', o') ∧ o.Keeps u (c.world mem) := by
  cases hb with
  | nil => exact .inl ⟨rfl, rfl⟩
  | function hp hb =>
    obtain ⟨r, hr⟩ := (sims _).after hp he hc
    exact .inr ⟨_, _, _, rfl, rfl, .function hr hw hb, .refl _ _⟩
  | instr hg hb => exact .inr ⟨_, _, (0, 0), rfl, rfl, .instr (calm := false) (K.back hw hg he) nofun hb, K.back_keeps⟩

/-- Less is left to do. -/
abbrev Less : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

theorem byItself_ends {g : M.Going} (h : ByItself g) {d : End M.Value} {u : M.World} (hs : M.step g = .ends d u) : ∃ v, d = .value v := by
  cases h with
  | stops h => rw [h] at hs; cases hs
  | next h => rw [h] at hs; cases hs
  | ends h => rw [h] at hs; cases hs; exact ⟨_, rfl⟩

/-- Each step of the second run is answered by the first one. -/
theorem Together.next (hL : L.Lawful) {r : Nat × Nat} {a : Conf F × Past mem} {d : Conf G} {o' : Past mem} {d' : Conf G} (h : Together sims r a (d, o')) (hs : step Q d = .next d')
    (hk : o'.Keeps (d.world mem) (d'.world mem)) : (∃ a' r', (reusing mem P).Plus a a' ∧ Together sims r' a' (d', o'.after Q d)) ∨
      (∃ r', Less r' r ∧ Together sims r' a (d', o'.after Q d)) ∨ (reusing mem P).MayStop a := by
  cases h with
  | soon hs' hc hr =>
    rw [hs] at hs'
    cases hs'
    rw [after_instr hc]
    exact .inr (.inl ⟨_, .right _ (Nat.lt_succ_self _), hr⟩)
  | @instr m r calm g h b b' o _ hg hc hb =>
    have hst := K.step hg
    generalize hx : M.step g = x at hst
    generalize hy : M.step h = y at hst
    cases hst with
    | @next g' h' hk' =>
      simp only [step, hy] at hs
      cases hs
      obtain ⟨n, hm, hg', hkg⟩ := hk' hk
      rw [after_instr (by simp [hy])]
      have first : (reusing mem P).next (⟨.instr g, b⟩, o) (⟨.instr g', b⟩, o) := reusing_next (by simp only [step, hx]) hkg (after_instr (by simp [hx])).symm
      refine .inl ⟨_, (0, 0), ⟨_, first, .here⟩, .instr hg' (fun h => ?_) (hb.later hL hm)⟩
      cases hc h with
      | stops h => rw [h] at hx; cases hx
      | next h hr => rw [h] at hx; cases hx; exact hr
      | ends h => rw [h] at hx; cases hx
    | needs => simp only [step, hy] at hs; cases hs
    | @calls f vs ws u w hk' =>
      simp only [step, hy] at hs
      cases hs
      obtain ⟨n, hm, hp, hg', hw, hkg⟩ := hk' hk
      have : calm = false := by
        cases calm with
        | false => rfl
        | true =>
          cases hc rfl with
          | stops h => rw [h] at hx; cases hx
          | next h => rw [h] at hx; cases hx
          | ends h => rw [h] at hx; cases hx
      subst this
      obtain ⟨r', hr⟩ := (sims f).enter hp
      rw [after_calls hy]
      have first : (reusing mem P).next (⟨.instr g, b⟩, o) (⟨.function f (F.enter (P f) vs) u, .instr g :: b⟩, o.called u) :=
        reusing_next (by simp only [step, hx]) hkg (after_calls hx).symm
      exact .inl ⟨_, _, ⟨_, first, .here⟩, .function hr hw (.instr hg' (hb.later hL hm))⟩
    | @ends d e u w hk' =>
      simp only [step, hy] at hs
      have hk₁ : o'.Keeps (mem.world h) w := by
        cases hb with
        | nil => cases hs
        | function => cases hs; exact hk
        | instr => cases hs; exact fun r hr => (K.back_keeps r hr).symm.trans (hk r hr)
      obtain ⟨n, hm, he, hw, hkg⟩ := hk' hk₁
      rcases (hb.later hL hm).back he (fun h => byItself_ends (hc h) hx) hw with ⟨_, h₂⟩ | ⟨c, c', r', h₁, h₂, ht, hkc⟩
      · rw [h₂] at hs; cases hs
      · rw [h₂] at hs; cases hs
        rw [after_instr (by simp [hy])]
        have first : (reusing mem P).next (⟨.instr g, b⟩, o) (c, o) :=
          reusing_next (by simp only [step, hx, h₁]) (fun r hr => (hkc r hr).trans (hkg r hr)) (after_instr (by simp [hx])).symm
        exact .inl ⟨(c, o), r', ⟨_, first, .here⟩, ht⟩
    | stops => exact .inr (.inr ⟨_, .here, _, .nothing, by simp only [step, hx]⟩)
  | @function m r f p q u w b b' o _ hr hw hb =>
    have start : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u)) := K.start_keeps
    cases (sims f).turn hr hw with
    | stops hm hs' => exact .inr (.inr ((hm.star start b).1.mayStop (hs'.mayStop start b)))
    | @goes n m' r' p' u' q' ht hm hn hl hw' hr' =>
      simp only [step, ht] at hs
      cases hs
      rw [after_function (by simp [ht])]
      have ht' : Together sims (r', 0) (⟨.function f p' u', b⟩, o) (⟨.function f q' w, b'⟩, o') := .function hr' hw' (hb.later hL hl)
      cases n with
      | zero => cases hm; exact .inr (.inl ⟨_, .left _ _ (by omega), ht'⟩)
      | succ n => exact .inl ⟨_, _, (hm.star start b).2 (by omega), ht'⟩
    | @alone n m' r' p' u' op ws k h v w' ht hh he hm hn hl hw' hr' =>
      simp only [step, ht] at hs
      cases hs
      rw [after_function (by simp [ht])]
      have last : Together sims (r', 1) (⟨.function f p' u', b⟩, o) (⟨.instr h, .function f q :: b'⟩, o') :=
        .soon (by simp only [step, he, goesBack]) (by simp [he]) (.function hr' hw' (hb.later hL hl))
      have ht' := last.path hh
      cases n with
      | zero => cases hm; exact .inr (.inl ⟨_, .left _ _ (by omega), ht'⟩)
      | succ n => exact .inl ⟨_, _, (hm.star start b).2 (by omega), ht'⟩
    | @runs n m' p' u' op vs op' ws g k h calm ht hm ht' hp hh hl hg hc hr' =>
      simp only [step, ht] at hs
      cases hs
      rw [after_function (by simp [ht])]
      have first : (reusing mem P).next (⟨.function f p' u', b⟩, o) (⟨.instr (M.start op vs u'), .function f p' :: b⟩, o) :=
        reusing_next (by simp only [step, ht']) start (after_function (by simp [ht'])).symm
      have last : Together sims (0, 0) (⟨.instr g, .function f p' :: b⟩, o) (⟨.instr h, .function f q :: b'⟩, o') :=
        .instr hg hc (.function hr' (hb.later hL hl))
      exact .inl ⟨_, _, (hm.star start b).1.plus ⟨_, first, hp.star _⟩, last.path hh⟩
    | @ends n m' p' u' d e ht hm ht' hl hw' he =>
      simp only [step, ht] at hs
      rcases (hb.later hL hl).back he nofun (K.returned f hw') with ⟨_, h₂⟩ | ⟨c, c', r', h₁, h₂, ht'', hkc⟩
      · rw [h₂] at hs; cases hs
      · rw [h₂] at hs; cases hs
        rw [after_ends ht]
        have last : (reusing mem P).next (⟨.function f p' u', b⟩, o) (c, o.returned f u') :=
          reusing_next (by simp only [step, ht', h₁]) (fun r hr => hkc r (by rw [Past.returned]; split <;> exact hr)) (after_ends ht').symm
        exact .inl ⟨_, r', (hm.star start b).1.plus ⟨_, last, .here⟩, ht''⟩

/-- What the second run ends with, the first one can end with. -/
theorem Together.ends (hL : L.Lawful) {r : Nat × Nat} {a : Conf F × Past mem} {d : Conf G} {o' : Past mem} {e : End M.Value} {w : M.World} (h : Together sims r a (d, o'))
    (hs : step Q d = .ended e w) :
    (∃ a' m e' u, (reusing mem P).Star a a' ∧ step P a'.1 = .ended e' u ∧ End.Alike (L.value m) e' e ∧ L.leaves m u w) ∨ (reusing mem P).MayStop a := by
  cases h with
  | soon hs' => rw [hs] at hs'; cases hs'
  | @instr m r calm g h b b' o _ hg hc hb =>
    have hst := hL.step (K.going hg)
    generalize hx : M.step g = x at hst
    generalize hy : M.step h = y at hst
    cases hst with
    | next | needs | calls => simp only [step, hy] at hs; cases hs
    | @ends n d e' u w' hm he hw =>
      simp only [step, hy] at hs
      cases hb with
      | nil => cases hs; exact .inl ⟨_, n, d, u, .here, by simp only [step, hx, goesBack], he, hL.world_leaves hw⟩
      | function | instr => cases hs
    | stops => exact .inr ⟨_, .here, _, .nothing, by simp only [step, hx]⟩
  | @function m r f p q u w' b b' o _ hr hw hb =>
    have start : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u)) := K.start_keeps
    cases (sims f).turn hr hw with
    | stops hm hs' => exact .inr ((hm.star start b).1.mayStop (hs'.mayStop start b))
    | goes ht | alone ht | runs ht => simp only [step, ht] at hs; cases hs
    | @ends n m' p' u' d e ht hm ht' hl hw' he =>
      simp only [step, ht] at hs
      cases hb with
      | nil => cases hs; exact .inl ⟨_, m', d, u', (hm.star start []).1, by simp only [step, ht', goesBack], he, hL.world_leaves (K.world hw')⟩
      | function | instr => cases hs

/-- What the second run waits for, the first one waits for, and both go on alike with what comes. -/
theorem Together.waits (hL : L.Lawful) {r : Nat × Nat} {a : Conf F × Past mem} {d : Conf G} {o' : Past mem} {h : M.Going} {k : M.Choice → Option (Conf G)}
    (ht : Together sims r a (d, o')) (hs : step Q d = .needs h k) :
    (∃ m g b l, a.1 = ⟨.instr g, b⟩ ∧ step P a.1 = .needs g l ∧ L.asks m g h ∧ ∀ x d', k x = some d' → o'.Keeps (d.world mem) (d'.world mem) →
      ∃ c r', l x = some c ∧ a.2.Keeps (a.1.world mem) (c.world mem) ∧ Together sims r' (c, a.2) (d', o')) ∨ (∃ g b, a.1 = ⟨.instr g, b⟩) ∧ (reusing mem P).MayStop a := by
  cases ht with
  | soon hs' => rw [hs] at hs'; cases hs'
  | @instr m r calm g h' b b' o _ hg hc hb =>
    have hst := K.step hg
    generalize hx : M.step g = x at hst
    generalize hy : M.step h' = y at hst
    cases hst with
    | next | calls => simp only [step, hy] at hs; cases hs
    | ends =>
      simp only [step, hy] at hs
      cases hb <;> cases hs
    | stops => exact .inr ⟨⟨_, _, rfl⟩, _, .here, _, .nothing, by simp only [step, hx]⟩
    | @needs l l' hk =>
      simp only [step, hy] at hs
      cases hs
      refine .inl ⟨m, g, b, fun x => (l x).map fun g' => ⟨.instr g', b⟩, rfl, by simp only [step, hx], hL.going_asks (K.going hg), fun x d' hd hkd => ?_⟩
      dsimp only at hd ⊢
      rcases hk x with ⟨_, h₂⟩ | ⟨g₁, h₁, hg₁, hh₁, hk'⟩
      · rw [h₂] at hd; cases hd
      · rw [hh₁] at hd
        cases hd
        obtain ⟨n, hm, hg', hkg⟩ := hk' hkd
        refine ⟨⟨.instr g₁, b⟩, (0, 0), by rw [hg₁]; rfl, hkg, .instr hg' (fun h => ?_) (hb.later hL hm)⟩
        cases hc h with
        | stops h => rw [h] at hx; cases hx
        | next h => rw [h] at hx; cases hx
        | ends h => rw [h] at hx; cases hx
  | @function m r f p q u w' b b' o _ hr hw hb =>
    simp only [step] at hs
    split at hs <;> first
      | (cases hs; done)
      | (unfold goesBack at hs; split at hs <;> cases hs)

/-- Where nothing is known of the second run, nothing is known of the first one. -/
theorem Together.stops {r : Nat × Nat} {a : Conf F × Past mem} {d : Conf G} {o' : Past mem} (ht : Together sims r a (d, o')) (hs : step Q d = .stopped) :
    (reusing mem P).MayStop a := by
  cases ht with
  | soon hs' => rw [hs] at hs'; cases hs'
  | @instr m r calm g h' b b' o _ hg hc hb =>
    have hst := K.step hg
    generalize hx : M.step g = x at hst
    generalize hy : M.step h' = y at hst
    cases hst with
    | next | calls | needs => simp only [step, hy] at hs; cases hs
    | ends => simp only [step, hy] at hs; cases hb <;> cases hs
    | stops => exact ⟨_, .here, _, .nothing, by simp only [step, hx]⟩
  | @function m r f p q u w b b' o _ hr hw hb =>
    have start : ∀ {o : Past mem} {op vs u}, o.Keeps u (mem.world (M.start op vs u)) := K.start_keeps
    cases (sims f).turn hr hw with
    | stops hm hs' => exact (hm.star start b).1.mayStop (hs'.mayStop start b)
    | goes ht | alone ht | runs ht => simp only [step, ht] at hs; cases hs
    | ends ht => simp only [step, ht] at hs; cases hb <;> cases hs

/-- spec 002 FR1, spec 001 FR2: what the new program does when objects are reused, the old one does when objects are reused. -/
theorem covers (hL : L.Lawful) (sims : ∀ f, Simulates K (P f) (Q f)) (g : M.Going) : Covers L g (reusing mem P) (reusing mem Q) := by
  let At (r : Nat × Nat) (a : Conf F × Past mem) (b : Conf G × Past mem) : Prop := ∃ a₁, Past.Reuses a a₁ ∧ Together sims r a₁ b
  have before {r a b d} (h : At r a b) (hr : Past.Reuses b d) : At r a d := by
    obtain ⟨a₁, h₁, h⟩ := h
    obtain ⟨a₂, h₂, h⟩ := h.reuses hr
    exact ⟨a₂, h₁.trans h₂, h⟩
  obtain ⟨m, hg⟩ := K.first g
  refine .of_ranks (A := reusing mem P) (B := reusing mem Q) (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf At
    ⟨(0, 0), _, .nothing, .instr (calm := false) hg nofun .nil⟩ (fun {r a b b'} hab hn => ?_) (fun {r a b s} hab hs => ?_) (fun {r a b h x b'} hab hw hg => ?_) (fun {r a b} hab hs => ?_)
  · obtain ⟨d, hr, hs, hl, ho⟩ := hn
    obtain ⟨a₁, h₁, h⟩ := before hab hr
    obtain ⟨b', o''⟩ := b'
    cases ho
    rcases h.next hL hs hl with ⟨a', r', hp, h⟩ | ⟨r', hl, h⟩ | h
    · exact .inl ⟨a', r', h₁.plus hp, a', .nothing, h⟩
    · exact .inr (.inl ⟨r', hl, a₁, h₁, h⟩)
    · exact .inr (.inr (h₁.mayStop h))
  · cases hs with
    | waits hw =>
      obtain ⟨k, hk⟩ := hw
      obtain ⟨a₁, h₁, h⟩ := hab
      rcases h.waits hL hk with ⟨m, g, l, k', he, hs, hm, _⟩ | ⟨⟨g, l, he⟩, hs⟩
      · cases h₁.instr (b := a₁) (o := a₁.2) (by rw [← he])
        exact .inl ⟨a, m, _, .here, .waits ⟨_, hs⟩, .waits hm⟩
      · exact .inr (h₁.mayStop hs)
    | ended he =>
      obtain ⟨d, hr, he⟩ := he
      obtain ⟨a₁, h₁, h⟩ := before hab hr
      rcases h.ends hL he with ⟨a', m, e', u, hr, hs, he, hw⟩ | hs
      · obtain ⟨a', hr, he'⟩ := h₁.ends hr hs
        exact .inl ⟨a', m, _, hr, .ended he', .ended he hw⟩
      · exact .inr (h₁.mayStop hs)
  · obtain ⟨g', k, hk, hx, hl, ho⟩ := hg
    obtain ⟨_, hw⟩ := hw
    rw [hk] at hw
    cases hw
    obtain ⟨a₁, h₁, ht⟩ := hab
    rcases ht.waits hL hk with ⟨m, g, l, k', he, hs, hm, hgo⟩ | ⟨⟨g, l, he⟩, hs⟩
    · cases h₁.instr (b := a₁) (o := a₁.2) (by rw [← he])
      obtain ⟨c, r', hc, hkc, ht'⟩ := hgo x b'.1 hx hl
      obtain ⟨b', o''⟩ := b'
      cases ho
      exact .inl ⟨a, g, m, (c, a.2), r', .here, ⟨_, hs⟩, hm, ⟨g, k', hs, hc, hkc, rfl⟩, _, .nothing, ht'⟩
    · exact .inr (h₁.mayStop hs)
  · obtain ⟨d, hr, hs⟩ := hs
    obtain ⟨a₁, h₁, h⟩ := before hab hr
    exact h₁.mayStop (h.stops hs)

end Simulates

/-! ## Equal worlds -/

/-- An instruction begins and goes on in the world that it gets, and there is no object in *undefined*. -/
structure Memory.Starts (mem : Memory M) : Prop where
  start : ∀ op vs u r, mem.cell (mem.world (M.start op vs u)) r = mem.cell u r
  back : ∀ g e u r, mem.cell (mem.world (M.back g e u)) r = mem.cell u r
  undefined : ∀ s, mem.onValue s M.undefined = M.undefined

/-- Two runs in the same world that remember the same. -/
def Recalls.equal {mem : Memory M} (hm : mem.Starts) : Recalls (.equal M) mem where
  World _ u w o o' := u = w ∧ o = o'
  Going _ g h o o' := g = h ∧ o = o'
  world h := h.1
  going h := h.1
  first _ := ⟨(), rfl, rfl⟩
  start op h hp := by rw [h.1, hp.eq]; exact ⟨rfl, h.2⟩
  back h hw he := by rw [h.1, show _ = _ from hw, he.eq]; exact ⟨rfl, h.2⟩
  step {m g h o o'} hg := by
    obtain ⟨rfl, rfl⟩ := hg
    cases M.step g with
    | next g' => exact .next fun hk => ⟨(), trivial, ⟨rfl, rfl⟩, hk⟩
    | needs k => exact .needs fun x => by cases k x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some g' => exact .inr ⟨g', g', rfl, rfl, fun hk => ⟨(), trivial, ⟨rfl, rfl⟩, hk⟩⟩
    | calls f vs w => exact .calls fun hk => ⟨(), trivial, Pairs.refl (fun _ => rfl) vs, rfl, ⟨rfl, rfl⟩, hk⟩
    | ends e w => exact .ends fun hk => ⟨(), trivial, .refl (fun _ => rfl) e, ⟨rfl, rfl⟩, hk⟩
    | stops => exact .stops
  returned f h := by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  replaces {m u w o o' f t c calls w'} h hc hr := by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(), t, c, calls, w', hc, hr, ⟨rfl, rfl⟩, ⟨fun h => congrArg _ h, fun h => congrArg _ h⟩⟩
  start_keeps _ _ := hm.start ..
  back_keeps _ _ := hm.back ..

/-! ## Without objects -/

/-- No objects at all. `world` can be anything then. -/
def Memory.none (world : M.Going → M.World) : Memory M where
  Ref := Empty
  Cell := Empty
  Rest := M.World
  cell _ r := r.elim
  rest w := w
  world := world
  onValue _ v := v
  onCell _ c := c
  onRest _ w := w
  onWaiting _ g := g

/-- Two runs in worlds that are alike, when nobody remembers anything but how many calls are running. -/
def Recalls.none {L : Likeness M} (hL : L.Lawful) (world : M.Going → M.World) : Recalls L (Memory.none world) where
  World m u w o o' := L.world m u w ∧ o.calls.length = o'.calls.length
  Going m g h o o' := L.going m g h ∧ o.calls.length = o'.calls.length
  world h := h.1
  going h := h.1
  first g := have ⟨m, h⟩ := hL.self g; ⟨m, h, rfl⟩
  start op h hp := ⟨hL.start op hp h.1, h.2⟩
  back h hw he := ⟨hL.back hw he h.1, h.2⟩
  step {m g h o o'} hg := by
    have hs := hL.step hg.1
    generalize M.step g = x at hs
    generalize M.step h = y at hs
    cases hs with
    | next hn hg' => exact .next fun _ => ⟨_, hn, ⟨hg', hg.2⟩, nofun⟩
    | needs hk =>
      refine .needs fun x => ?_
      rcases hk x with h | ⟨n, g', h', h₁, h₂, hn, hg'⟩
      · exact .inl h
      · exact .inr ⟨g', h', h₁, h₂, fun _ => ⟨n, hn, ⟨hg', hg.2⟩, nofun⟩⟩
    | calls hn hp hw hg' => exact .calls fun _ => ⟨_, hn, hp, hg', ⟨hw, congrArg (· + 1) hg.2⟩, nofun⟩
    | ends hn he hw => exact .ends fun _ => ⟨_, hn, he, ⟨hw, hg.2⟩, nofun⟩
    | stops => exact .stops
  returned {m u w o o'} f h := by
    refine ⟨h.1, ?_⟩
    have := h.2
    simp only [Past.returned]
    cases hc : o.calls with
    | nil => rw [hc] at this; rw [List.length_eq_zero_iff.mp this.symm]; simpa [hc] using this
    | cons => rw [hc] at this; cases hc' : o'.calls with
      | nil => rw [hc'] at this; cases this
      | cons => rw [hc'] at this; exact Nat.succ.inj this
  replaces {m u w o o' f t c calls w'} h hc hr := by
    have hw : w' = w := hr.still
    subst hw
    cases hc' : o.calls with
    | nil => have := h.2; rw [hc', hc] at this; cases this
    | cons c' calls' =>
      refine ⟨m, t, c', calls', u, rfl, ?_, ⟨h.1, ?_⟩, ⟨id, id⟩⟩
      · exact ⟨nofun, nofun, nofun, nofun, nofun, nofun, rfl, nofun, nofun, rfl⟩
      · have := h.2
        rw [hc', hc] at this
        exact this
  start_keeps := nofun
  back_keeps := nofun

/-- Nothing changes when no value is changed. -/
def Form.Maps (F : Form M) : Prop := ∀ p, F.map (fun v => v) p = p

section
variable {F : Form M} {P : Program F} {world : M.Going → M.World}

theorem below_none (hF : F.Maps) (s : Empty → Empty) (below : List (Layer F)) : below.map (·.on (Memory.none world) s) = below := by
  induction below with
  | nil => rfl
  | cons l below ih =>
    rw [List.map_cons, ih]
    cases l with
    | function => exact congrArg (· :: below) (congrArg _ (hF _))
    | instr => rfl

theorem reuses_none (hF : F.Maps) {a b : Conf F × Past (Memory.none world)} (h : Past.Reuses a b) : b.1 = a.1 := by
  induction h with
  | nothing => rfl
  | @objects f p w w' below o c calls s d hc hr _ ih =>
    have hw : w' = w := hr.still
    subst hw
    rw [ih, below_none hF s below]
    exact congrArg (fun p => (⟨.function f p w', below⟩ : Conf F)) (hF p)

theorem next_none (hF : F.Maps) {a b : Conf F × Past (Memory.none world)} (h : (reusing (.none world) P).next a b) : (plain P).next a.1 b.1 := by
  obtain ⟨d, hr, hs, _⟩ := h
  rw [reuses_none hF hr] at hs
  exact hs

theorem star_none (hF : F.Maps) {a b : Conf F × Past (Memory.none world)} (h : (reusing (.none world) P).Star a b) : (plain P).Star a.1 b.1 :=
  h.map (S := plain P) Prod.fst fun _ _ => next_none hF

theorem plus_none (hF : F.Maps) {a b : Conf F × Past (Memory.none world)} (h : (reusing (.none world) P).Plus a b) : (plain P).Plus a.1 b.1 :=
  have ⟨_, h, hr⟩ := h; ⟨_, next_none hF h, star_none hF hr⟩

theorem mayStop_none (hF : F.Maps) {a : Conf F × Past (Memory.none world)} (h : (reusing (.none world) P).MayStop a) : (plain P).MayStop a.1 := by
  obtain ⟨t, hr, d, hr', hs⟩ := h
  rw [reuses_none hF hr'] at hs
  exact ⟨_, star_none hF hr, hs⟩

end

/-- Without a world no function ever runs. -/
theorem Same.no_world {L : Likeness M} (hL : L.Lawful) {F G : Form M} {P : Program F} {Q : Program G} (h : M.World → False) : Same L P Q := by
  refine .of_covers hL fun g => ?_
  obtain ⟨m, hg⟩ := hL.self g
  refine .of_states (A := plain P) (B := plain Q) (fun a b => ∃ m g h, a = ⟨.instr g, []⟩ ∧ b = ⟨.instr h, []⟩ ∧ L.going m g h) (fun _ => 0) ⟨m, g, g, rfl, rfl, hg⟩ ?_ ?_ ?_ ?_
  · rintro _ _ b' ⟨m, g, g', rfl, rfl, hg⟩ hn
    have hs := hL.step hg
    generalize hx : M.step g = x at hs
    generalize hy : M.step g' = y at hs
    cases hs with
    | next hm hg' =>
      have hn : step Q _ = _ := hn
      simp only [step, hy] at hn
      cases hn
      exact .inl ⟨_, ⟨_, show step P _ = _ by simp only [step, hx], .here⟩, _, _, _, rfl, rfl, hg'⟩
    | needs => have hn : step Q _ = _ := hn; simp only [step, hy] at hn; cases hn
    | calls _ _ hw => exact (h ‹_›).elim
    | ends _ _ hw => exact (h ‹_›).elim
    | stops => exact .inr (.inr ⟨_, .here, show step P _ = _ by simp only [step, hx]⟩)
  · rintro _ _ s ⟨m, g, g', rfl, rfl, hg⟩ hs
    have hst := hL.step hg
    generalize hx : M.step g = x at hst
    generalize hy : M.step g' = y at hst
    cases hs with
    | ended he => exact (h ‹_›).elim
    | waits hw =>
      obtain ⟨k, hk⟩ := hw
      cases hst with
      | needs =>
        simp only [step, hy] at hk
        cases hk
        exact .inl ⟨_, m, _, .here, .waits ⟨_, by simp only [step, hx]; rfl⟩, .waits (hL.going_asks hg)⟩
      | next => simp only [step, hy] at hk; cases hk
      | calls | ends => exact (h ‹_›).elim
      | stops => exact .inr ⟨_, .here, show step P _ = _ by simp only [step, hx]⟩
  · rintro _ _ g'' x b' ⟨m, g, g', rfl, rfl, hg⟩ hw hgets
    have hst := hL.step hg
    generalize hx : M.step g = y at hst
    generalize hy : M.step g' = z at hst
    obtain ⟨g₃, k, hk, hb⟩ := hgets
    obtain ⟨_, hw⟩ := hw
    rw [hk] at hw
    cases hw
    cases hst with
    | needs hn =>
      simp only [step, hy] at hk
      cases hk
      rcases hn x with ⟨_, h₂⟩ | ⟨n, g₁, g₂, h₁, h₂, _, hg'⟩
      · dsimp only at hb; rw [h₂] at hb; cases hb
      · dsimp only at hb
        rw [h₂] at hb
        cases hb
        refine .inl ⟨_, g, m, ⟨.instr g₁, []⟩, .here, ⟨_, by simp only [step, hx]; rfl⟩, hL.going_asks hg, ⟨g, _, by simp only [step, hx]; rfl, ?_⟩, n, g₁, g₂, rfl, rfl, hg'⟩
        rw [h₁]; rfl
    | next => simp only [step, hy] at hk; cases hk
    | calls | ends => exact (h ‹_›).elim
    | stops => exact .inr ⟨_, .here, show step P _ = _ by simp only [step, hx]⟩
  · rintro _ _ ⟨m, g, g', rfl, rfl, hg⟩ hs
    have hst := hL.step hg
    generalize hx : M.step g = y at hst
    generalize hy : M.step g' = z at hst
    have hs : step Q _ = _ := hs
    cases hst with
    | next | needs => simp only [step, hy] at hs; cases hs
    | calls | ends => exact (h ‹_›).elim
    | stops => exact ⟨_, .here, show step P _ = _ by simp only [step, hx]⟩

/-- spec 002 FR1: the two programs are the same. -/
theorem Simulates.same {L : Likeness M} (hL : L.Lawful) {F G : Form M} (hF : F.Maps) {P : Program F} {Q : Program G} {world : M.Going → M.World}
    (sims : ∀ f, Simulates (.none hL world) (P f) (Q f)) : Same L P Q := by
  refine .of_covers hL fun g => ?_
  obtain ⟨m, hg⟩ := (Recalls.none hL world).first g
  refine .of_ranks (A := plain P) (B := plain Q) (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf (fun r a b => ∃ o o', Together sims r (a, o) (b, o'))
    ⟨(0, 0), _, _, .instr (calm := false) hg nofun .nil⟩ (fun {r a b b'} hab hn => ?_) (fun {r a b s} hab hs => ?_) (fun {r a b h x b'} hab hw hg => ?_) (fun {r a b} hab hs => ?_)
  · obtain ⟨o, o', h⟩ := hab
    rcases h.next hL hn nofun with ⟨a', r', hp, h⟩ | ⟨r', hl, h⟩ | h
    · exact .inl ⟨a'.1, r', plus_none hF hp, _, _, h⟩
    · exact .inr (.inl ⟨r', hl, _, _, h⟩)
    · exact .inr (.inr (mayStop_none hF h))
  · obtain ⟨o, o', h⟩ := hab
    cases hs with
    | waits hw =>
      obtain ⟨k, hk⟩ := hw
      rcases h.waits hL hk with ⟨m, g, l, k', he, hs, hm, _⟩ | ⟨_, hs⟩
      · exact .inl ⟨a, m, _, .here, .waits ⟨_, hs⟩, .waits hm⟩
      · exact .inr (mayStop_none hF hs)
    | ended he =>
      rcases h.ends hL he with ⟨a', m, e', u, hr, hs, he, hw⟩ | hs
      · exact .inl ⟨a'.1, m, _, star_none hF hr, .ended hs, .ended he hw⟩
      · exact .inr (mayStop_none hF hs)
  · obtain ⟨o, o', ht⟩ := hab
    obtain ⟨g', k, hk, hx⟩ := hg
    obtain ⟨_, hw⟩ := hw
    rw [hk] at hw
    cases hw
    rcases ht.waits hL hk with ⟨m, g, l, k', he, hs, hm, hgo⟩ | ⟨_, hs⟩
    · obtain ⟨c, r', hc, _, ht'⟩ := hgo x b' hx nofun
      exact .inl ⟨a, g, m, c, r', .here, ⟨_, hs⟩, hm, ⟨g, k', hs, hc⟩, _, _, ht'⟩
    · exact .inr (mayStop_none hF hs)
  · obtain ⟨o, o', h⟩ := hab
    exact mayStop_none hF (h.stops hs)

end ReactCompiler
