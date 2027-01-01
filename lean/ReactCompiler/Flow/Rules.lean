import ReactCompiler.Flow.Simulation
import ReactCompiler.Rules

/-!
# The rules come through a pass

The Rules of React are about what people write, and the blocks are in what the passes have made of it. A rule speaks of each instruction on the way, so that a new function does the same as
the old one isn't enough: what their instructions are for React has to be the same, too (`Rules.pairing`).

Then the new program keeps the rules when the old one does (`Rules.Kept.pass`). The worlds of both are equal, so each object of the one run is the same in the other one. The old program
must do nothing of which the meaning says that nothing is known, since a rule says nothing of what comes after that.
-/

namespace ReactCompiler.Rules

variable {M : Meaning} {mem : Memory M}

/-- It comes to a value at once, and nothing has changed. -/
def AtOnce (op : M.Op) (vs : List M.Value) (v : M.Value) : Prop := ∀ w, M.step (M.start op vs w) = .ends (.value v) w

/-- What a pass has to keep to. -/
def pairing (A : Footing mem) {F G : Form M} (role : F.Place → Role) (role' : G.Place → Role) : Pairing F G where
  left p op vs := (role p).isHook = false ∧ ∃ v, AtOnce op vs v
  right q op ws := role' q = .computes ∧ (∀ w, A.sees (fun _ => False) (M.start op ws w)) ∧ ∃ v, AtOnce op ws v ∧ Only mem.onValue (fun _ => False) v
  both p op vs q op' ws := role p = role' q ∧ (∀ w, M.start op vs w = M.start op' ws w) ∧ (∀ v ∈ ws, v ∈ vs) ∧ ws.head? = vs.head? ∧ ((role p).isHook = true → ws = vs)

section
variable {F : Form M} (P : Program F)

/-- From here on the program never does anything of which nothing is known, whatever comes from outside. -/
def NeverStops (x : State (F := F) mem) : Prop := ∀ y, After P x y → step P y.1 ≠ .stopped

variable (role : M.Fn → F.Place → Role) (component render : M.Fn → Bool)

/-- Some steps of a run, with what is remembered of it. -/
inductive Went (x : State (F := F) mem × List (Note mem F) × List (M.World × List M.Fn)) : State (F := F) mem × List (Note mem F) × List (M.World × List M.Fn) → Prop where
  | here : Went x x
  | writes {c o c' ns l} (h : Went x ((c, o), ns, l)) (hs : Writes P c c') (hk : o.Leaves c c') :
      Went x ((c', o.after P c), notes P role (c, o) (c', o.after P c) ns, rendered component render c l)
  | reuses {f p w w' below o call calls s ns l} (h : Went x ((⟨.function f p w, below⟩, o), ns, l)) (hc : o.calls = call :: calls) (hs : o.Replaces s call f w w') :
      Went x ((⟨.function f (F.map (mem.onValue s) p) w', below.map (·.on mem s)⟩, o.with s call calls), ns, l)

variable {P role component render}

theorem Went.trans {x y z} (h : Went (mem := mem) P role component render x y) (h' : Went P role component render y z) : Went P role component render x z := by
  induction h' with
  | here => exact h
  | writes _ hs hk ih => exact ih.writes hs hk
  | reuses _ hc hs ih => exact ih.reuses hc hs

theorem Went.after {x y} (h : Went (mem := mem) P role component render x y) : After P x.1 y.1 := by
  induction h with
  | here => exact .here
  | writes _ hs hk ih => exact ih.more (.writes hs hk)
  | reuses _ hc hs ih => exact ih.more (.reuses hc hs)

theorem Went.told {x y} (h : Went (mem := mem) P role component render x y) {g : M.Going} (hx : Told P role g x.1 x.2.1) : Told P role g y.1 y.2.1 := by
  induction h with
  | here => exact hx
  | writes _ hs hk ih => exact ih.writes hs hk
  | reuses _ hc hs ih => exact ih.reuses hc hs

theorem Went.renders {x y} (h : Went (mem := mem) P role component render x y) {g : M.Going} (hx : Renders P component render g x.1 x.2.2) : Renders P component render g y.1 y.2.2 := by
  induction h with
  | here => exact hx
  | writes _ hs hk ih => exact ih.writes hs hk
  | reuses _ hc hs ih => exact ih.reuses hc hs

theorem NeverStops.later {x y : State (F := F) mem} (h : NeverStops P x) (hl : After P x y) : NeverStops P y := fun z hz => h z (hl.trans hz)

theorem with_same (V : mem.Ref → Prop) (w : M.World) : with_ mem V w w = V := funext fun _ => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩

/-- What a function does without an instruction, or with its end, leaves the world as it is. -/
theorem function_world {A : Footing mem} (hA : A.Lawful) {f : M.Fn} {p : F.Place} {w : M.World} {b : List (Layer F)} {c : Conf F} (h : Writes P ⟨.function f p w, b⟩ c) :
    c.world mem = w := by
  rcases h with h | ⟨g, k, x, h, _⟩
  · simp only [step] at h
    split at h
    · cases h; rfl
    · cases h; exact hA.world_start ..
    · unfold goesBack at h
      split at h <;> cases h
      · rfl
      · exact hA.world_back ..
    · cases h
  · simp only [step] at h
    split at h <;> first
      | (cases h; done)
      | (unfold goesBack at h; split at h <;> cases h)

/-- Nothing is running in the first one of these calls, and it is one of `f`. -/
def Idle (f : M.Fn) (ns : List (Note mem F)) : Prop := ∀ n ∈ ns.head?, n.fn = f ∧ n.now = none

/-- What a function does by itself is forgotten again. -/
theorem moves_went {A : Footing mem} (hA : A.Lawful) {G : Form M} {role' : G.Place → Role} {f : M.Fn} {o : Past mem} {n : Nat} {p p' : F.Place} {u u' : M.World}
    (h : Moves (pairing A (role f) role').left (P f) o n p u p' u') (b : List (Layer F)) :
    u' = u ∧ ∀ ns l, Idle f ns → Went P role component render ((⟨.function f p u, b⟩, o), ns, l) ((⟨.function f p' u, b⟩, o), ns, l) := by
  induction h with
  | here => exact ⟨rfl, fun _ _ _ => .here⟩
  | @goes n p p' p'' u u'' ht _ ih =>
    obtain ⟨rfl, ih⟩ := ih
    refine ⟨rfl, fun ns l hn => .trans ?_ (ih ns l hn)⟩
    have := Went.writes (mem := mem) (role := role) (component := component) (render := render) (.here (x := ((⟨.function f p u'', b⟩, o), ns, l)))
      (show Writes P _ ⟨.function f p' u'', b⟩ from .inl (by simp only [step, ht])) (fun _ _ => rfl)
    rw [after_function (by simp [ht])] at this
    have hns : notes P role (⟨.function f p u'', b⟩, o) (⟨.function f p' u'', b⟩, o) ns = ns := by cases ns <;> simp only [notes, ht]
    rw [hns] at this
    exact this
  | @runs n p p'' op vs g v u u' u'' ht hj hp hs hk _ ih =>
    obtain ⟨rfl, ih⟩ := ih
    obtain ⟨hh, v₀, hv⟩ := hj
    have hv := hv u
    cases hp with
    | next h => rw [h] at hv; cases hv
    | here =>
      rw [hs] at hv
      cases hv
      refine ⟨rfl, fun ns l hn => .trans ?_ (ih ns l hn)⟩
      have h₁ := Went.writes (mem := mem) (role := role) (component := component) (render := render) (.here (x := ((⟨.function f p u, b⟩, o), ns, l)))
        (show Writes P _ ⟨.instr (M.start op vs u), .function f p :: b⟩ from .inl (by simp only [step, ht])) (fun r _ => by show mem.cell (mem.world _) r = _; rw [hA.world_start]; rfl)
      rw [after_function (by simp [ht])] at h₁
      have h₂ := h₁.writes (show Writes P _ ⟨.function f (F.after (P f) p (.value v)) u, b⟩ from .inl (by simp only [step, hs, goesBack]))
        (fun r _ => by show _ = mem.cell (mem.world _) r; rw [hA.world_start]; rfl)
      rw [after_instr (by simp [hs])] at h₂
      have hl : rendered component render (⟨.instr (M.start op vs u), .function f p :: b⟩ : Conf F) (rendered component render (⟨.function f p u, b⟩ : Conf F) l) = l := by
        simp only [rendered, hs]
      have hns : notes P role (⟨.instr (M.start op vs u), .function f p :: b⟩, o) (⟨.function f (F.after (P f) p (.value v)) u, b⟩, o)
          (notes P role (⟨.function f p u, b⟩, o) (⟨.instr (M.start op vs u), .function f p :: b⟩, o) ns) = ns := by
        cases ns with
        | nil => simp only [notes, hs]
        | cons m ms =>
          obtain ⟨hf, hnow⟩ := hn m rfl
          simp only [notes, ht, hs, Note.done]
          refine congrArg (· :: ms) ?_
          obtain ⟨fn, own, since, now⟩ := m
          simp only at hf hnow
          subst hf hnow
          simp only
          have hown : with_ mem own (Conf.world mem (⟨.function fn p u, b⟩ : Conf F)) (Conf.world mem (⟨.function fn (F.after (P fn) p (.value v)) u, b⟩ : Conf F)) = own := with_same own u
          rw [hown]
          split <;> first
            | rfl
            | (next h => rw [h] at hh; cases hh)
      rw [hl, hns] at h₂
      exact h₂

/-- An instruction goes on by itself. -/
theorem path_after {o : Past mem} {g g' : M.Going} (h : Path o g g') (b : List (Layer F)) : After P (⟨.instr g, b⟩, o) (⟨.instr g', b⟩, o) := by
  induction h with
  | here => exact .here
  | @next g g' h hs hk _ ih =>
    have := After.more (.here (P := P)) (.writes (o := o) (c := ⟨.instr g, b⟩) (c' := ⟨.instr g', b⟩) (.inl (by simp only [step, hs])) hk)
    rw [after_instr (by simp [hs])] at this
    exact this.trans ih

theorem byItself_before {o : Past mem} {g g' : M.Going} (h : Path o g g') (hg : ByItself g') : ByItself g := by
  induction h with
  | here => exact hg
  | next hs _ _ ih => exact .next hs (ih hg)

end

/-! ## Both runs -/

section
variable {F G : Form M} {P : Program F} {Q : Program G} {A : Footing mem} {role : M.Fn → F.Place → Role} {role' : M.Fn → G.Place → Role} {hm : mem.Starts}
variable (sims : ∀ f, Simulates (.equal hm) (pairing A (role f) (role' f)) (P f) (Q f))

/-- States of two runs that belong together. The worlds are equal, and so is what stands for something else. -/
inductive Beside : State (F := F) mem → State (F := G) mem → Prop where
  | function {r f p q w b b' o} (hr : (sims f).At () r p q) (hb : Simulates.Below sims () false b b') : Beside (⟨.function f p w, b⟩, o) (⟨.function f q w, b'⟩, o)
  | instr {calm g b b' o} (hc : calm = true → ByItself g) (hb : Simulates.Below sims () calm b b') : Beside (⟨.instr g, b⟩, o) (⟨.instr g, b'⟩, o)
  /-- The second one runs something by itself. -/
  | alone {r f p q op ws v w b b' o} (hj : (pairing A (role f) (role' f)).right q op ws) (hv : AtOnce op ws v) (hr : (sims f).At () r p (G.after (Q f) q (.value v)))
      (hb : Simulates.Below sims () false b b') : Beside (⟨.function f p w, b⟩, o) (⟨.instr (M.start op ws w), .function f q :: b'⟩, o)

/-- What is remembered of a call in both runs. -/
structure Like (n : Note mem F) (n' : Note mem G) : Prop where
  fn : n.fn = n'.fn
  own : n.own = n'.own
  since : Beside sims n.since n'.since
  never : NeverStops P n.since

/-- Of a call that waits for an instruction. -/
structure Busy (n : Note mem F) (n' : Note mem G) : Prop extends Like sims n n' where
  now : ∃ p vs y q ws y', n.now = some (p, vs, y) ∧ n'.now = some (q, ws, y') ∧ y.1.world mem = y'.1.world mem ∧ role n.fn p = role' n.fn q ∧ (∀ v ∈ ws, v ∈ vs) ∧ ws.head? = vs.head? ∧
    ((role n.fn p).isHook = true → ws = vs)

/-- Of what waits below. The calls further down may be missing. `true` says that an instruction is above. -/
inductive Under : Bool → List (Layer F) → List (Note mem F) → List (Note mem G) → Prop where
  | none {i b} : Under i b [] []
  | function {f p b n n' ns ns'} (hf : n.fn = f) (hn : Busy sims n n') (h : Under false b ns ns') : Under true (.function f p :: b) (n :: ns) (n' :: ns')
  | instr {g b ns ns'} (h : Under true b ns ns') : Under false (.instr g :: b) ns ns'

/-- What is remembered in both runs goes together. -/
inductive Fit : State (F := F) mem → State (F := G) mem → List (Note mem F) → List (Note mem G) → Prop where
  | none {x x'} : Fit x x' [] []
  | function {f p q w b b' o n n' ns ns'} (hf : n.fn = f) (hn : Like sims n n') (h₁ : n.now = none) (h₂ : n'.now = none) (h : Under sims false b ns ns') :
      Fit (⟨.function f p w, b⟩, o) (⟨.function f q w, b'⟩, o) (n :: ns) (n' :: ns')
  | instr {g b b' o ns ns'} (h : Under sims true b ns ns') : Fit (⟨.instr g, b⟩, o) (⟨.instr g, b'⟩, o) ns ns'
  | alone {f p q g ws w b b' o n n' ns ns' y'} (hf : n.fn = f) (hn : Like sims n n') (h₁ : n.now = none) (h₂ : n'.now = some (q, ws, y')) (hy : y'.1.world mem = w)
      (hrole : role' f q = .computes) (h : Under sims false b ns ns') : Fit (⟨.function f p w, b⟩, o) (⟨.instr g, .function f q :: b'⟩, o) (n :: ns) (n' :: ns')

/-- How the two functions go on when the first one has done what it does by itself. -/
inductive Meet (f : M.Fn) (p : F.Place) (q : G.Place) (w : M.World) : Prop where
  | goes {r q'} (h : G.turn (Q f) q = .goes q') (hr : (sims f).At () r p q')
  | alone {r op ws v} (h : G.turn (Q f) q = .runs op ws) (hj : (pairing A (role f) (role' f)).right q op ws) (hv : AtOnce op ws v)
      (hr : (sims f).At () r p (G.after (Q f) q (.value v)))
  | runs {calm op vs op' ws} (h : G.turn (Q f) q = .runs op' ws) (h' : F.turn (P f) p = .runs op vs) (hj : (pairing A (role f) (role' f)).both p op vs q op' ws)
      (hc : calm = true → ByItself (M.start op vs w)) (hw : (sims f).Waits () calm p q)
  | ends {e} (h : G.turn (Q f) q = .ends e) (h' : F.turn (P f) p = .ends e)

variable {sims}

theorem Beside.world (hA : A.Lawful) {x x'} (h : Beside sims x x') : x.1.world mem = x'.1.world mem := by
  cases h with
  | function | instr => rfl
  | alone => exact (hA.world_start ..).symm

theorem Under.map {i : Bool} {b : List (Layer F)} {ns ns'} (h : Under sims i b ns ns') (s : mem.Ref → mem.Ref) : Under sims i (b.map (·.on mem s)) ns ns' := by
  induction h with
  | none => exact .none
  | function hf hn _ ih => exact .function hf hn ih
  | instr _ ih => exact .instr ih

theorem idle_cons {n : Note mem F} {f : M.Fn} (hf : n.fn = f) (h : n.now = none) (ns : List (Note mem F)) : Idle f (n :: ns) := fun m hm => by cases hm; exact ⟨hf, h⟩

section
variable {component render : M.Fn → Bool}

theorem meets (hA : A.Lawful) {r : Nat} {f : M.Fn} {p : F.Place} {q : G.Place} {w : M.World} {b : List (Layer F)} {o : Past mem} (h : (sims f).At () r p q)
    (hn : NeverStops P (⟨.function f p w, b⟩, o)) :
    ∃ p₁, (∀ ns l, Idle f ns → Went P role component render ((⟨.function f p w, b⟩, o), ns, l) ((⟨.function f p₁ w, b⟩, o), ns, l)) ∧ Meet sims f p₁ q w := by
  cases (sims f).turn h (show (Recalls.equal hm).World () w w o o from ⟨rfl, rfl⟩) with
  | @stops n p' u' hmv hs =>
    exfalso
    obtain ⟨rfl, hw⟩ := moves_went (component := component) (render := render) hA hmv b
    have ha := (hw [] [] nofun).after
    rcases hs with ht | ⟨op, vs, g, ht, hp, hs⟩
    · exact hn _ ha (by simp only [step, ht])
    · have h₁ := ha.more (.writes (.inl (show step P _ = .next ⟨.instr (M.start op vs u'), .function f p' :: b⟩ by simp only [step, ht]))
        (fun r _ => by show mem.cell (mem.world _) r = _; rw [hA.world_start]; rfl))
      rw [after_function (by simp [ht])] at h₁
      exact hn _ (h₁.trans (path_after hp _)) (by simp only [step, hs])
  | @goes n m' r' p' u' q' ht hmv _ _ _ hr =>
    obtain ⟨rfl, hw⟩ := moves_went (component := component) (render := render) hA hmv b
    exact ⟨p', hw, .goes ht hr⟩
  | @alone n m' r' p' u' op ws k g v w' ht hj hh hs hmv _ _ _ hr =>
    obtain ⟨rfl, hw⟩ := moves_went (component := component) (render := render) hA hmv b
    obtain ⟨v₀, hv, _⟩ := hj.2.2
    have hv' := hv u'
    cases hh with
    | next h => rw [h] at hv'; cases hv'
    | here =>
      rw [hs] at hv'
      cases hv'
      exact ⟨p', hw, .alone ht hj hv hr⟩
  | @runs n m' p' u' op vs op' ws g k g' calm ht hmv ht' hj hp hh _ hg hc hr =>
    obtain ⟨rfl, hw⟩ := moves_went (component := component) (render := render) hA hmv b
    exact ⟨p', hw, .runs ht ht' hj (fun h => byItself_before hp (hc h)) hr⟩
  | @ends n m' p' u' d e ht hmv ht' _ _ he =>
    obtain ⟨rfl, hw⟩ := moves_went (component := component) (render := render) hA hmv b
    cases he.eq
    exact ⟨p', hw, .ends ht ht'⟩

theorem running_same {calm : Bool} {b : List (Layer F)} {b' : List (Layer G)} (h : Simulates.Below sims () calm b b') : running component b = running component b' := by
  induction h with
  | nil => rfl
  | function _ _ ih => exact congrArg (_ || ·) ih
  | instr _ _ ih => exact congrArg (false || ·) ih

/-- Both functions have ended, and what is below goes on. -/
theorem ends_step {f : M.Fn} {p : F.Place} {q : G.Place} {w : M.World} {b : List (Layer F)} {b' : List (Layer G)} {o : Past mem} {e : End M.Value} (hp : F.turn (P f) p = .ends e)
    (hq : G.turn (Q f) q = .ends e) (hb : Simulates.Below sims () false b b') {d : Conf G} (hs : Writes Q ⟨.function f q w, b'⟩ d) :
    ∃ c, Writes P ⟨.function f p w, b⟩ c ∧ Beside sims (c, o.after P ⟨.function f p w, b⟩) (d, o.after Q ⟨.function f q w, b'⟩) ∧
      ∀ ns ns', Under sims false b ns ns' → Fit sims (c, o.after P ⟨.function f p w, b⟩) (d, o.after Q ⟨.function f q w, b'⟩) ns ns' := by
  rw [after_ends hp, after_ends hq]
  have hs : goesBack Q e w b' = .next d := by
    rcases hs with h | ⟨g, k, x, h, _⟩
    · simpa only [step, hq] using h
    · simp only [step, hq] at h; unfold goesBack at h; split at h <;> cases h
  cases hb with
  | nil => cases hs
  | @function _ f₂ p₂ q₂ b b' hw hb =>
    cases hs
    obtain ⟨r, hr⟩ := (sims f₂).after hw (End.Alike.refl (fun _ => rfl) e) nofun
    exact ⟨_, .inl (by simp only [step, hp]; rfl), .function hr hb, fun ns ns' hu => by cases hu; exact .none⟩
  | @instr _ g h b b' hg hb =>
    cases hs
    cases (show g = h from hg)
    exact ⟨_, .inl (by simp only [step, hp]; rfl), .instr (calm := false) nofun hb, fun ns ns' hu => by
      cases hu with
      | none => exact .none
      | instr hu => exact .instr hu⟩

/-- Both functions run an instruction. -/
theorem runs_step (hA : A.Lawful) {calm : Bool} {f : M.Fn} {p : F.Place} {q : G.Place} {w : M.World} {b : List (Layer F)} {b' : List (Layer G)} {o : Past mem} {op op' : M.Op}
    {vs ws : List M.Value} (hp : F.turn (P f) p = .runs op vs) (hq : G.turn (Q f) q = .runs op' ws) (hj : (pairing A (role f) (role' f)).both p op vs q op' ws)
    (hc : calm = true → ByItself (M.start op vs w)) (hw : (sims f).Waits () calm p q) (hb : Simulates.Below sims () false b b') {d : Conf G} (hs : Writes Q ⟨.function f q w, b'⟩ d) :
    ∃ c, Writes P ⟨.function f p w, b⟩ c ∧ c.world mem = w ∧ Beside sims (c, o.after P ⟨.function f p w, b⟩) (d, o.after Q ⟨.function f q w, b'⟩) ∧
      ∀ ns ns', Fit sims (⟨.function f p w, b⟩, o) (⟨.function f q w, b'⟩, o) ns ns' → Fit sims (c, o.after P ⟨.function f p w, b⟩) (d, o.after Q ⟨.function f q w, b'⟩)
        (notes P role (⟨.function f p w, b⟩, o) (c, o.after P ⟨.function f p w, b⟩) ns) (notes Q role' (⟨.function f q w, b'⟩, o) (d, o.after Q ⟨.function f q w, b'⟩) ns') := by
  rw [after_function (by simp [hp]), after_function (by simp [hq])]
  have hs : d = ⟨.instr (M.start op vs w), .function f q :: b'⟩ := by
    rcases hs with h | ⟨g, k, x, h, _⟩
    · simp only [step, hq] at h; cases h; rw [hj.2.1]
    · simp only [step, hq] at h; cases h
  subst hs
  refine ⟨⟨.instr (M.start op vs w), .function f p :: b⟩, .inl (by simp only [step, hp]), hA.world_start .., .instr hc (.function hw hb), fun ns ns' hf => ?_⟩
  cases hf with
  | none => exact .none
  | function hf hn h₁ h₂ hu =>
    simp only [notes, hp, hq]
    refine .instr (.function hf ⟨⟨hn.fn, hn.own, hn.since, hn.never⟩, _, _, _, _, _, _, rfl, rfl, rfl, ?_⟩ hu)
    simp only
    rw [hf]
    exact ⟨hj.1, hj.2.2⟩

theorem Busy.done {n : Note mem F} {n' : Note mem G} (h : Busy sims n n') {x : State (F := F) mem} {x' : State (F := G) mem} (hx : Beside sims x x') (hn : NeverStops P x)
    (hw : x.1.world mem = x'.1.world mem) :
    Like sims (n.done role x) (n'.done role' x') ∧ (n.done role x).now = none ∧ (n'.done role' x').now = none ∧ (n.done role x).fn = n.fn := by
  obtain ⟨⟨hfn, hown, hsince, hnever⟩, p, vs, y, q, ws, y', hp, hq, hy, hr, _, _, hk⟩ := h
  obtain ⟨fn, own, since, now⟩ := n
  obtain ⟨fn', own', since', now'⟩ := n'
  simp only at hfn hown hsince hnever hp hq hr hk
  subst hfn hown hp hq
  simp only [Note.done]
  rw [← hr]
  cases hr' : role fn p with
  | hook => exact ⟨⟨rfl, rfl, hx, hn⟩, rfl, rfl, rfl⟩
  | lends =>
    cases hk (by rw [hr']; rfl)
    refine ⟨⟨rfl, ?_, hx, hn⟩, rfl, rfl, rfl⟩
    simp only [hy]
  | _ => exact ⟨⟨rfl, by simp only [hy, hw], hsince, hnever⟩, rfl, rfl, rfl⟩

/-- The same instruction does the same in both runs. -/
theorem instr_step {calm : Bool} {g : M.Going} {b : List (Layer F)} {b' : List (Layer G)} {o : Past mem} (hc : calm = true → ByItself g)
    (hb : Simulates.Below sims () calm b b') {d : Conf G} (hs : Writes Q ⟨.instr g, b'⟩ d) :
    ∃ c, Writes P ⟨.instr g, b⟩ c ∧ Beside sims (c, o.after P ⟨.instr g, b⟩) (d, o.after Q ⟨.instr g, b'⟩) ∧
      (∀ l, rendered component render (⟨.instr g, b⟩ : Conf F) l = rendered component render (⟨.instr g, b'⟩ : Conf G) l) ∧
      (NeverStops P (c, o.after P ⟨.instr g, b⟩) → ∀ ns ns', Under sims true b ns ns' → Fit sims (c, o.after P ⟨.instr g, b⟩) (d, o.after Q ⟨.instr g, b'⟩)
        (notes P role (⟨.instr g, b⟩, o) (c, o.after P ⟨.instr g, b⟩) ns) (notes Q role' (⟨.instr g, b'⟩, o) (d, o.after Q ⟨.instr g, b'⟩) ns')) := by
  cases hg : M.step g with
  | next g' =>
    rw [after_instr (by simp [hg]), after_instr (by simp [hg])]
    have hd : d = ⟨.instr g', b'⟩ := by rcases hs with h | ⟨_, _, _, h, _⟩ <;> simp only [step, hg] at h <;> cases h; rfl
    subst hd
    refine ⟨⟨.instr g', b⟩, .inl (by simp only [step, hg]), .instr (fun h => ?_) hb, fun l => by simp only [rendered, hg], fun _ ns ns' hu => by simpa only [notes, hg] using .instr hu⟩
    cases hc h with
    | stops h => rw [h] at hg; cases hg
    | next h hr => rw [h] at hg; cases hg; exact hr
    | ends h => rw [h] at hg; cases hg
  | needs k =>
    rw [after_instr (by simp [hg]), after_instr (by simp [hg])]
    obtain ⟨x, g', hx, rfl⟩ : ∃ x g', k x = some g' ∧ d = ⟨.instr g', b'⟩ := by
      rcases hs with h | ⟨_, k', x, h, hx⟩ <;> simp only [step, hg] at h <;> cases h
      obtain ⟨g', hx', rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ⟨x, g', hx', rfl⟩
    refine ⟨⟨.instr g', b⟩, .inr ⟨g, _, x, by simp only [step, hg]; rfl, by simp only [hx, Option.map_some]⟩, .instr (fun h => ?_) hb, fun l => by simp only [rendered, hg],
      fun _ ns ns' hu => by simpa only [notes, hg] using .instr hu⟩
    cases hc h with
    | stops h => rw [h] at hg; cases hg
    | next h => rw [h] at hg; cases hg
    | ends h => rw [h] at hg; cases hg
  | calls f vs w =>
    rw [after_calls hg, after_calls hg]
    have hd : d = ⟨.function f (G.enter (Q f) vs) w, .instr g :: b'⟩ := by rcases hs with h | ⟨_, _, _, h, _⟩ <;> simp only [step, hg] at h <;> cases h; rfl
    subst hd
    have : calm = false := by
      cases calm with
      | false => rfl
      | true => cases hc rfl with
        | stops h => rw [h] at hg; cases hg
        | next h => rw [h] at hg; cases hg
        | ends h => rw [h] at hg; cases hg
    subst this
    obtain ⟨r, hr⟩ := (sims f).enter (m := ()) (Pairs.refl (fun _ => rfl) vs)
    have hbeside : Beside sims (⟨.function f (F.enter (P f) vs) w, .instr g :: b⟩, o.called w) (⟨.function f (G.enter (Q f) vs) w, .instr g :: b'⟩, o.called w) := .function hr (.instr rfl hb)
    refine ⟨_, .inl (by simp only [step, hg]), hbeside, fun l => by simp only [rendered, hg, running_same hb], fun hn ns ns' hu => ?_⟩
    simp only [notes, hg]
    exact .function rfl ⟨rfl, rfl, hbeside, hn⟩ rfl rfl (.instr hu)
  | ends e u =>
    rw [after_instr (by simp [hg]), after_instr (by simp [hg])]
    have hs : goesBack Q e u b' = .next d := by
      rcases hs with h | ⟨_, k, x, h, _⟩
      · simpa only [step, hg] using h
      · simp only [step, hg] at h; unfold goesBack at h; split at h <;> cases h
    cases hb with
    | nil => cases hs
    | @function _ f₂ p₂ q₂ b b' hw hb =>
      cases hs
      obtain ⟨r, hr⟩ := (sims f₂).after hw (End.Alike.refl (fun _ => rfl) e) fun h => Simulates.byItself_ends (hc h) hg
      have hbeside : Beside sims (⟨.function f₂ (F.after (P f₂) p₂ e) u, b⟩, o) (⟨.function f₂ (G.after (Q f₂) q₂ e) u, b'⟩, o) := .function hr hb
      refine ⟨_, .inl (by simp only [step, hg]; rfl), hbeside, fun l => by simp only [rendered, hg], fun hn ns ns' hu => ?_⟩
      simp only [notes, hg]
      cases hu with
      | none => exact .none
      | function hf hn' hu =>
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hn'.done hbeside hn rfl
        exact .function (h₄.trans hf) h₁ h₂ h₃ hu
    | @instr _ g₂ h₂ b b' hg₂ hb =>
      cases hs
      cases (show g₂ = h₂ from hg₂)
      refine ⟨_, .inl (by simp only [step, hg]; rfl), .instr (calm := false) nofun hb, fun l => by simp only [rendered, hg], fun _ ns ns' hu => ?_⟩
      simp only [notes, hg]
      cases hu
      exact .none
  | stops => exfalso; rcases hs with h | ⟨_, _, _, h, _⟩ <;> simp only [step, hg] at h <;> cases h

theorem Fit.idle {f : M.Fn} {p : F.Place} {q : G.Place} {w : M.World} {b : List (Layer F)} {b' : List (Layer G)} {o : Past mem} {ns ns'}
    (h : Fit sims (⟨.function f p w, b⟩, o) (⟨.function f q w, b'⟩, o) ns ns') : Idle f ns := by
  cases h with
  | none => exact nofun
  | function hf _ h₁ => exact idle_cons hf h₁ _

/-- Where the first function is makes no difference to what is remembered. -/
theorem Fit.place {f : M.Fn} {p p' : F.Place} {q q' : G.Place} {w w' : M.World} {b : List (Layer F)} {b' b'' : List (Layer G)} {o o' : Past mem} {ns ns'}
    (h : Fit sims (⟨.function f p w, b⟩, o) (⟨.function f q w, b'⟩, o) ns ns') : Fit sims (⟨.function f p' w', b⟩, o') (⟨.function f q' w', b''⟩, o') ns ns' := by
  cases h with
  | none => exact .none
  | function hf hn h₁ h₂ hu => exact .function hf hn h₁ h₂ hu

/-- Each step of the new run is answered by steps of the old one. -/
theorem Beside.writes (hA : A.Lawful) {x : State (F := F) mem} {c d : Conf G} {o : Past mem} (h : Beside sims x (c, o)) (hn : NeverStops P x) (hs : Writes Q c d) (hk : o.Leaves c d) :
    ∃ z, Beside sims z (d, o.after Q c) ∧ ∀ ns ns' l, Fit sims x (c, o) ns ns' → ∃ ns₁, Went P role component render (x, ns, l) (z, ns₁, rendered component render c l) ∧
      Fit sims z (d, o.after Q c) ns₁ (notes Q role' (c, o) (d, o.after Q c) ns') := by
  cases h with
  | @function r f p q w b b' _ hr hb =>
    obtain ⟨p₁, hw, hm⟩ := meets (component := component) (render := render) hA hr hn
    have hn₁ : NeverStops P (⟨.function f p₁ w, b⟩, o) := hn.later (hw [] [] nofun).after
    cases hm with
    | @goes r q' h hr' =>
      have hd : d = ⟨.function f q' w, b'⟩ := by rcases hs with h' | ⟨_, _, _, h', _⟩ <;> simp only [step, h] at h' <;> cases h'; rfl
      subst hd
      rw [after_function (by simp [h])]
      refine ⟨_, .function hr' hb, fun ns ns' l hf => ⟨ns, hw ns l hf.idle, ?_⟩⟩
      have : notes Q role' (⟨.function f q w, b'⟩, o) (⟨.function f q' w, b'⟩, o) ns' = ns' := by cases ns' <;> simp only [notes, h]
      rw [this]
      exact hf.place
    | @alone r op ws v h hj hv hr' =>
      have hd : d = ⟨.instr (M.start op ws w), .function f q :: b'⟩ := by rcases hs with h' | ⟨_, _, _, h', _⟩ <;> simp only [step, h] at h' <;> cases h'; rfl
      subst hd
      rw [after_function (by simp [h])]
      refine ⟨_, .alone hj hv hr' hb, fun ns ns' l hf => ⟨ns, hw ns l hf.idle, ?_⟩⟩
      cases hf with
      | none => exact .none
      | function hf hl h₁ h₂ hu =>
        simp only [notes, h]
        exact .alone hf ⟨hl.fn, hl.own, hl.since, hl.never⟩ h₁ rfl rfl hj.1 hu
    | runs h h' hj hc hw' =>
      obtain ⟨c₁, hs₁, hcw, hbeside, hfit⟩ := runs_step (o := o) hA h' h hj hc hw' hb hs
      refine ⟨_, hbeside, fun ns ns' l hf => ⟨_, (hw ns l hf.idle).writes hs₁ fun r _ => by rw [hcw]; rfl, hfit ns ns' hf.place⟩⟩
    | ends h h' =>
      obtain ⟨c₁, hs₁, hbeside, hfit⟩ := ends_step (o := o) h' h hb hs
      refine ⟨_, hbeside, fun ns ns' l hf => ⟨_, (hw ns l hf.idle).writes hs₁ fun r _ => by rw [function_world hA hs₁]; rfl, ?_⟩⟩
      cases hf with
      | none => exact .none
      | function hf hl h₁ h₂ hu => simp only [notes, h, h']; exact hfit _ _ hu
  | @instr calm g b b' _ hc hb =>
    obtain ⟨c₁, hs₁, hbeside, hl, hfit⟩ := instr_step (component := component) (render := render) (o := o) hc hb hs
    have hw₁ : c₁.world mem = d.world mem := hbeside.world hA
    have hk₁ : o.Leaves ⟨.instr g, b⟩ c₁ := fun r hr => by rw [hw₁]; exact hk r hr
    refine ⟨_, hbeside, fun ns ns' l hf => ⟨_, by rw [← hl l]; exact Went.here.writes hs₁ hk₁, hfit (hn.later (.more .here (.writes hs₁ hk₁))) ns ns' ?_⟩⟩
    cases hf with
    | none => exact .none
    | instr hu => exact hu
  | @alone r f p q op ws v w b b' _ hj hv hr hb =>
    have hv := hv w
    have hd : d = ⟨.function f (G.after (Q f) q (.value v)) w, b'⟩ := by rcases hs with h' | ⟨_, _, _, h', _⟩ <;> simp only [step, hv, goesBack] at h' <;> cases h'; rfl
    subst hd
    rw [after_instr (by simp [hv])]
    refine ⟨_, .function hr hb, fun ns ns' l hf => ⟨ns, by simp only [rendered, hv]; exact .here, ?_⟩⟩
    cases hf with
    | none => simp only [notes, hv]; exact .none
    | @alone _ _ _ _ _ _ _ _ _ n n' _ _ y' hf hl h₁ h₂ hy hrole hu =>
      simp only [notes, hv, Note.done, h₂]
      rw [show role' n'.fn q = .computes by rw [← hl.fn, hf]; exact hrole]
      refine .function hf ⟨hl.fn, ?_, hl.since, hl.never⟩ h₁ rfl hu
      simp only [hy]
      exact hl.own.trans (with_same _ _).symm

/-- What is replaced in the new run is replaced in the old one. -/
theorem Beside.reuses {x : State (F := F) mem} {f : M.Fn} {q : G.Place} {w w' : M.World} {b' : List (Layer G)} {o : Past mem} {call : Call mem} {calls : List (Call mem)}
    {s : mem.Ref → mem.Ref} (h : Beside sims x (⟨.function f q w, b'⟩, o)) (hc : o.calls = call :: calls) (hs : o.Replaces s call f w w') :
    ∃ z, Beside sims z (⟨.function f (G.map (mem.onValue s) q) w', b'.map (·.on mem s)⟩, o.with s call calls) ∧
      ∀ ns ns' l, Fit sims x (⟨.function f q w, b'⟩, o) ns ns' → Went P role component render (x, ns, l) (z, ns, l) ∧
        Fit sims z (⟨.function f (G.map (mem.onValue s) q) w', b'.map (·.on mem s)⟩, o.with s call calls) ns ns' := by
  cases h with
  | @function r _ p _ _ b _ _ hr hb =>
    have hsw : Swaps (.equal M) mem () () s s := ⟨fun h => congrArg _ h, fun h => congrArg _ h⟩
    refine ⟨_, .function ((sims f).swaps hr hsw) (hb.swaps hsw), fun ns ns' l hf => ⟨Went.here.reuses hc hs, ?_⟩⟩
    cases hf with
    | none => exact .none
    | function hf hl h₁ h₂ hu => exact .function hf hl h₁ h₂ (hu.map s)

end

/-- What can come later in the new run can come later in the old one. -/
theorem Beside.later (hA : A.Lawful) {x : State (F := F) mem} {x' y' : State (F := G) mem} (h : Beside sims x x') (hn : NeverStops P x) (ha : After Q x' y') :
    ∃ y, After P x y ∧ Beside sims y y' := by
  induction ha with
  | here => exact ⟨x, .here, h⟩
  | more _ hs ih =>
    obtain ⟨y, hy, hb⟩ := ih
    cases hs with
    | writes hs hk =>
      obtain ⟨z, hz, hw⟩ := hb.writes (component := fun _ => false) (render := fun _ => false) hA (hn.later hy) hs hk
      obtain ⟨_, hw, _⟩ := hw [] [] [] .none
      exact ⟨z, hy.trans hw.after, hz⟩
    | reuses hc hs =>
      obtain ⟨z, hz, hw⟩ := hb.reuses (component := fun _ => false) (render := fun _ => false) hc hs
      exact ⟨z, hy.trans (hw [] [] [] .none).1.after, hz⟩

/-- What nobody changes in the old run, nobody changes in the new one. -/
theorem Beside.fixed (hA : A.Lawful) {x : State (F := F) mem} {x' : State (F := G) mem} (h : Beside sims x x') (hn : NeverStops P x) {r : mem.Ref} (hf : Fixed P x r) : Fixed Q x' r := by
  intro y' hy' c' hc'
  obtain ⟨y, hy, hb⟩ := h.later hA hn hy'
  cases hb with
  | function => rw [function_world hA hc']; rfl
  | @alone _ _ _ _ _ _ _ w =>
    rename_i hv _ _
    have hv := hv w
    have hd : c'.world mem = w := by rcases hc' with h' | ⟨_, _, _, h', _⟩ <;> simp only [step, hv, goesBack] at h' <;> cases h'; rfl
    rw [hd]
    show _ = mem.cell (mem.world _) r
    rw [hA.world_start]
  | @instr _ g b _ o hc hbelow =>
    obtain ⟨c, hs, hbeside, _⟩ := instr_step (component := fun _ => false) (render := fun _ => false) (o := o) hc hbelow hc'
    have := hf _ hy c hs
    rw [hbeside.world hA] at this
    exact this

/-! ## The rules -/

theorem starts_beside (g : M.Going) : Beside sims (⟨.instr g, []⟩, .none mem) (⟨.instr g, []⟩, .none mem) := .instr (calm := false) nofun .nil

section
variable (hA : A.Lawful) {g : M.Going} (hn : NeverStops P (⟨.instr g, []⟩, .none mem))
include hA hn

/-- Each run of the new program has one of the old program beside it. -/
theorem told_beside {x' : State (F := G) mem} {ns' : List (Note mem G)} (h : Told Q role' g x' ns') : ∃ x ns, Told P role g x ns ∧ Beside sims x x' ∧ Fit sims x x' ns ns' := by
  induction h with
  | start => exact ⟨_, [], .start, starts_beside g, .none⟩
  | writes _ hs hk ih =>
    obtain ⟨x, ns, ht, hb, hf⟩ := ih
    obtain ⟨z, hz, hw⟩ := hb.writes (component := fun _ => false) (render := fun _ => false) hA (hn.later ht.after) hs hk
    obtain ⟨ns₁, hw, hf⟩ := hw ns _ [] hf
    exact ⟨z, ns₁, hw.told ht, hz, hf⟩
  | reuses _ hc hs ih =>
    obtain ⟨x, ns, ht, hb, hf⟩ := ih
    obtain ⟨z, hz, hw⟩ := hb.reuses (component := fun _ => false) (render := fun _ => false) hc hs
    obtain ⟨hw, hf⟩ := hw ns _ [] hf
    exact ⟨z, ns, hw.told ht, hz, hf⟩

/-- And it renders the same. -/
theorem renders_beside {component render : M.Fn → Bool} {x' : State (F := G) mem} {l : List (M.World × List M.Fn)} (h : Renders Q component render g x' l) :
    ∃ x, Renders P component render g x l ∧ After P (⟨.instr g, []⟩, .none mem) x ∧ Beside sims x x' := by
  induction h with
  | start => exact ⟨_, .start, .here, starts_beside g⟩
  | writes _ hs hk ih =>
    obtain ⟨x, hr, ha, hb⟩ := ih
    obtain ⟨z, hz, hw⟩ := hb.writes (component := component) (render := render) hA (hn.later ha) hs hk
    obtain ⟨_, hw, _⟩ := hw [] [] _ .none
    exact ⟨z, hw.renders hr, ha.trans hw.after, hz⟩
  | reuses _ hc hs ih =>
    obtain ⟨x, hr, ha, hb⟩ := ih
    obtain ⟨z, hz, hw⟩ := hb.reuses (component := component) (render := render) hc hs
    obtain ⟨hw, _⟩ := hw [] [] _ .none
    exact ⟨z, hw.renders hr, ha.trans hw.after, hz⟩

omit hA hn in
theorem under_mem {i : Bool} {b : List (Layer F)} {ns : List (Note mem F)} {ns' : List (Note mem G)} (h : Under sims i b ns ns') {n' : Note mem G} (hn : n' ∈ ns') :
    ∃ n ∈ ns, Busy sims n n' := by
  induction h with
  | none => cases hn
  | instr _ ih => exact ih hn
  | function _ hb _ ih =>
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨_, List.mem_cons_self, hb⟩
    · obtain ⟨n, hn, hb⟩ := ih hn; exact ⟨n, List.mem_cons_of_mem _ hn, hb⟩

/-- While the new run has an instruction on its way, the old one has the same one, or the new one computes something by itself. -/
theorem told_instr {x' : State (F := G) mem} {ns' : List (Note mem G)} (h : Told Q role' g x' ns') {g' : M.Going} (hg : x'.1.now = .instr g') :
    (∃ b b' o ns, x' = (⟨.instr g', b'⟩, o) ∧ Told P role g (⟨.instr g', b⟩, o) ns ∧ Beside sims (⟨.instr g', b⟩, o) (⟨.instr g', b'⟩, o) ∧ Under sims true b ns ns') ∨
      ∃ f q op ws v w b' o, g' = M.start op ws w ∧ x' = (⟨.instr g', .function f q :: b'⟩, o) ∧ (pairing A (role f) (role' f)).right q op ws ∧ AtOnce op ws v ∧
        ∀ n' ms', ns' = n' :: ms' → ∃ ws' y', n'.now = some (q, ws', y') ∧ role' n'.fn q = .computes ∧ y'.1.world mem = w := by
  obtain ⟨x, ns, ht, hb, hf⟩ := told_beside (sims := sims) hA hn h
  cases hb with
  | function => cases hg
  | @instr calm g₁ b b' o hc hbelow =>
    cases hg
    refine .inl ⟨b, b', o, ns, rfl, ht, .instr hc hbelow, ?_⟩
    cases hf with
    | none => exact .none
    | instr hu => exact hu
  | @alone r f p q op ws v w b b' o hj hv hr hbelow =>
    cases hg
    refine .inr ⟨f, q, op, ws, v, w, b', o, rfl, rfl, hj, hv, fun n' ms' he => ?_⟩
    subst he
    cases hf with
    | alone hf hl _ h₂ hy hrole => exact ⟨_, _, h₂, by rw [← hl.fn, hf]; exact hrole, hy⟩

omit hA hn in
/-- What the new program does next with an instruction, the old one does, too. -/
theorem Beside.instr_writes (hA : A.Lawful) {g' : M.Going} {b : List (Layer F)} {b' : List (Layer G)} {o : Past mem} (h : Beside sims (⟨.instr g', b⟩, o) (⟨.instr g', b'⟩, o)) {d : Conf G}
    (hs : Writes Q ⟨.instr g', b'⟩ d) : ∃ c, Writes P ⟨.instr g', b⟩ c ∧ Beside sims (c, o.after P ⟨.instr g', b⟩) (d, o.after Q ⟨.instr g', b'⟩) := by
  cases h with
  | instr hc hb =>
    obtain ⟨c, hs, hb, _⟩ := instr_step (component := fun _ => false) (render := fun _ => false) (o := o) hc hb hs
    exact ⟨c, hs, hb⟩

variable (sims)
include sims

/-- The new program does nothing either of which nothing is known. -/
theorem NeverStops.pass : NeverStops Q (⟨.instr g, []⟩, .none mem) := by
  intro y' hy' hs
  obtain ⟨y, hy, hb⟩ := (starts_beside (sims := sims) g).later hA hn hy'
  have hn := hn.later hy
  cases hb with
  | function hr hbelow =>
    obtain ⟨p₁, _, hm⟩ := meets (component := fun _ => false) (render := fun _ => false) hA hr hn
    cases hm with
    | goes h | alone h | runs h => simp only [step, h] at hs; cases hs
    | ends h => simp only [step, h] at hs; unfold goesBack at hs; split at hs <;> cases hs
  | @instr _ g' b _ o _ _ =>
    refine hn _ .here ?_
    show step P ⟨.instr g', b⟩ = .stopped
    have hs : step Q ⟨.instr g', _⟩ = .stopped := hs
    cases hg : M.step g' with
    | stops => simp only [step, hg]
    | ends => simp only [step, hg] at hs; unfold goesBack at hs; split at hs <;> cases hs
    | _ => simp only [step, hg] at hs; cases hs
  | @alone _ _ _ _ _ _ _ w _ _ _ _ hv => simp only [step, hv w, goesBack] at hs; cases hs

variable {render : M.Fn → Bool} {R : React M}

/-- spec 002 FR2: when a program keeps the Rules of React, it still keeps them after a pass that goes along with it and keeps to `pairing`. The old program does nothing of which the meaning
says that nothing is known. -/
theorem Kept.pass (K : Kept P role A render R g) : Kept Q role' A render R g := by
  have works {b : List (Layer F)} {o : Past mem} {ns : List (Note mem F)} {g' : M.Going} {x' ns' n' q ws y'} (ht : Told P role g (⟨.instr g', b⟩, o) ns)
      (w : Works mem Q role' render g x' ns' n' q ws y') {n : Note mem F} (hmem : n ∈ ns) (hb : Busy sims n n') :
      ∃ p vs y, Works mem P role render g (⟨.instr g', b⟩, o) ns n p vs y ∧ y.1.world mem = y'.1.world mem ∧ role n.fn p = role' n'.fn q ∧ ws.head? = vs.head? ∧ ∀ v ∈ ws, v ∈ vs := by
    obtain ⟨p, vs, y, q₁, ws₁, y₁, hp, hq, hy, hr, hvs, hh, _⟩ := hb.now
    rw [w.now] at hq
    cases hq
    have hr : role n.fn p = role' n'.fn q := by rw [← hb.fn]; exact hr
    exact ⟨p, vs, y, ⟨ht, hmem, by rw [hb.fn]; exact w.render, hp, by rw [hr]; exact w.noHook⟩, hy, hr, hh, hvs⟩
  intro r
  cases r with
  | looks =>
    intro x' ns' n' q ws y' g' w hg
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v, w₁, b', o, rfl, rfl, hj, _⟩
    · obtain ⟨n, hmem, hbusy⟩ := under_mem hu w.note
      obtain ⟨p, vs, y, wP, hy, _⟩ := works ht w hmem hbusy
      refine hA.sees_more (fun t h => ?_) (K .looks wP rfl)
      rw [← hbusy.own, ← hbusy.since.world hA, ← hy]
      exact h.imp_left fun h => ⟨h.1, h.2.1, hbusy.since.fixed hA hbusy.never h.2.2⟩
    · exact hA.sees_more (fun _ h => h.elim) (hj.2.1 w₁)
  | quiet =>
    intro x' ns' n' q ws y' c' w hr hs t ht hne
    obtain ⟨⟨now, b'⟩, o⟩ := x'
    cases now with
    | function f q₁ w₁ => exact absurd (by rw [function_world hA hs]; rfl) hne
    | instr g' =>
      rcases told_instr (sims := sims) hA hn w.told rfl with ⟨b, b'', o', ns, he, htold, hb, hu⟩ | ⟨f, q₁, op, ws₁, v, w₁, b'', o', rfl, he, hj, hv, _⟩
      · cases he
        obtain ⟨n, hmem, hbusy⟩ := under_mem hu w.note
        obtain ⟨p, vs, y, wP, hy, hrole, hh, _⟩ := works htold w hmem hbusy
        obtain ⟨c, hsP, hbc⟩ := hb.instr_writes hA hs
        have hwc : c.world mem = c'.world mem := hbc.world hA
        have := K .quiet wP (by rw [hrole]; exact hr) hsP t ht (by rw [hwc]; exact hne)
        rw [hy, hrole, ← hh] at this
        exact this
      · cases he
        refine absurd ?_ hne
        have hv := hv w₁
        have hd : c'.world mem = w₁ := by rcases hs with h' | ⟨_, _, _, h', _⟩ <;> simp only [step, hv, goesBack] at h' <;> cases h'; rfl
        rw [hd]
        show _ = mem.cell (mem.world _) t
        rw [hA.world_start]
  | reads =>
    intro x' ms' n' q ws y' g' v w₂ w hr hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v₁, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, hrole, _⟩ := works ht w List.mem_cons_self hbusy
        rw [← hy]
        exact K .reads wP (by rw [hrole]; exact hr) rfl hs
    · obtain ⟨_, _, hnow, hrole, _⟩ := htop n' ms' rfl
      rw [w.now] at hnow; cases hnow
      rw [hrole] at hr; cases hr
  | computes =>
    intro x' ms' n' q ws y' g' v w₂ w hr hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v₁, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, hrole, _⟩ := works ht w List.mem_cons_self hbusy
        exact K .computes wP (by rw [hrole]; exact hr) rfl hs
    · obtain ⟨v₂, hv₂, ho⟩ := hj.2.2
      rw [hv₂ w₁] at hs; cases hs
      exact ho
  | makes =>
    intro x' ms' n' q ws y' g' v w₂ w hr hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v₁, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, hrole, _⟩ := works ht w List.mem_cons_self hbusy
        rw [← hy]
        exact K .makes wP (by rw [hrole]; exact hr) rfl hs
    · obtain ⟨_, _, hnow, hrole, _⟩ := htop n' ms' rfl
      rw [w.now] at hnow; cases hnow
      rw [hrole] at hr
      rcases hr with hr | hr | hr <;> cases hr
  | closes =>
    intro x' ms' n' q ws y' g' v w₂ w hr hg hs u hu'
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v₁, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, hrole, _, hvs⟩ := works ht w List.mem_cons_self hbusy
        exact K .closes wP (by rw [hrole]; exact hr) rfl hs u (hvs u hu')
    · obtain ⟨_, _, hnow, hrole, _⟩ := htop n' ms' rfl
      rw [w.now] at hnow; cases hnow
      rw [hrole] at hr
      exact (hr.elim nofun nofun)
  | given =>
    intro f q w b' o ms' n' op ws c' hT hrender hq hr hs t ho hreach
    obtain ⟨x, ns, ht, hb, hf⟩ := told_beside (sims := sims) hA hn hT
    have hnx := hn.later ht.after
    cases hb with
    | function hr' hbelow =>
      obtain ⟨p₁, hw, hm⟩ := meets (component := fun _ => false) (render := fun _ => false) hA hr' hnx
      cases hf with
      | @function _ _ _ _ _ _ _ n _ ns _ hfn hl h₁ h₂ hu =>
        have hw := hw (n :: ns) [] (idle_cons hfn h₁ ns)
        cases hm with
        | goes h => rw [hq] at h; cases h
        | ends h => rw [hq] at h; cases h
        | alone h hj =>
          rw [hq] at h; cases h
          rw [hj.1] at hr
          exact (hr.elim nofun nofun)
        | runs h h' hj hc hw' =>
          rw [hq] at h; cases h
          obtain ⟨c, hsP, hwc, hbc, _⟩ := runs_step (o := o) hA h' hq hj hc hw' hbelow hs
          have hfix := K .given (hw.told ht) hrender h' (by rw [hj.1]; exact hr) hsP t (by rw [hl.own]; exact ho) fun S hS hv => hreach S hS fun v hv' => hv v (hj.2.2.1 v hv')
          exact hbc.fixed hA (hnx.later (hw.after.more (.writes hsP fun r _ => by rw [hwc]; rfl))) hfix
  | elements =>
    intro x' ms' n' q ws y' g' e w₂ c' w hr hg hs hsQ hk t ht
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, htold, hb, hu⟩ | ⟨f, q₁, op, ws₁, v₁, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, hrole, _⟩ := works htold w List.mem_cons_self hbusy
        obtain ⟨c, hsP, hbc⟩ := hb.instr_writes hA hsQ
        have hwc : c.world mem = c'.world mem := hbc.world hA
        have hkP := fun r hr => (congrArg (fun w => mem.cell w r) hwc).trans (hk r hr)
        refine hbc.fixed hA ((hn.later htold.after).later (.more .here (.writes hsP hkP))) ?_
        exact K .elements wP (by rw [hrole]; exact hr) rfl hs hsP hkP t (by rw [hy]; exact ht)
    · obtain ⟨_, _, hnow, hrole, _⟩ := htop n' ms' rfl
      rw [w.now] at hnow; cases hnow
      rw [hrole] at hr
      exact (hr.elim nofun nofun)
  | ended =>
    intro f q w b' o ms' n' e c' hT hrender hq hs t ho
    obtain ⟨x, ns, ht, hb, hf⟩ := told_beside (sims := sims) hA hn hT
    have hnx := hn.later ht.after
    cases hb with
    | function hr' hbelow =>
      obtain ⟨p₁, hw, hm⟩ := meets (component := fun _ => false) (render := fun _ => false) hA hr' hnx
      cases hf with
      | @function _ _ _ _ _ _ _ n _ ns _ hfn hl h₁ h₂ hu =>
        have hw := hw (n :: ns) [] (idle_cons hfn h₁ ns)
        cases hm with
        | goes h | alone h | runs h => rw [hq] at h; cases h
        | ends h h' =>
          rw [hq] at h; cases h
          obtain ⟨c, hsP, hbc, _⟩ := ends_step (o := o) h' hq hbelow hs
          have hfix := K .ended (hw.told ht) hrender h' hsP t (by rw [hl.own]; exact ho)
          exact hbc.fixed hA (hnx.later (hw.after.more (.writes hsP fun r _ => by rw [function_world hA hsP]; rfl))) hfix
  | alone =>
    intro x' ns' n' q ws y' g' f us w₂ w hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v, w₁, b', o, rfl, rfl, hj, hv, _⟩
    · obtain ⟨n, hmem, hbusy⟩ := under_mem hu w.note
      obtain ⟨p, vs, y, wP, _⟩ := works ht w hmem hbusy
      exact K .alone wP rfl hs
    · rw [hv w₁] at hs; cases hs
  | called =>
    intro x' l hl
    obtain ⟨x, hr, _⟩ := renders_beside (sims := sims) hA hn hl
    exact K .called hr
  | order =>
    intro x' l hl
    obtain ⟨x, hr, _⟩ := renders_beside (sims := sims) hA hn hl
    exact K .order hr
  | asks =>
    intro x' ns' n' q ws y' g' k w hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v, w₁, b', o, rfl, rfl, hj, hv, _⟩
    · obtain ⟨n, hmem, hbusy⟩ := under_mem hu w.note
      obtain ⟨p, vs, y, wP, _⟩ := works ht w hmem hbusy
      exact K .asks wP rfl hs
    · rw [hv w₁] at hs; cases hs
  | rest =>
    intro x' ms' n' q ws y' g' e w₂ w hg hs
    rcases told_instr (sims := sims) hA hn w.told hg with ⟨b, b', o, ns, rfl, ht, hb, hu⟩ | ⟨f, q₁, op, ws₁, v, w₁, b', o, rfl, rfl, hj, hv, htop⟩
    · cases hu with
      | function _ hbusy _ =>
        obtain ⟨p, vs, y, wP, hy, _⟩ := works ht w List.mem_cons_self hbusy
        rw [← hy]
        exact K .rest wP rfl hs
    · obtain ⟨_, _, hnow, _, hy⟩ := htop n' ms' rfl
      rw [w.now] at hnow; cases hnow
      rw [hv w₁] at hs; cases hs
      rw [hy]
  | meets =>
    intro f q q' w w' b b₂ o o₂ h₁ h₂ hr
    obtain ⟨x₁, ha₁, hb₁⟩ := (starts_beside (sims := sims) g).later hA hn h₁
    obtain ⟨x₂, ha₂, hb₂⟩ := hb₁.later hA (hn.later ha₁) h₂
    cases hb₁ with
    | function => cases hb₂ with
      | function => exact K .meets ha₁ ha₂ hr

end

end

end ReactCompiler.Rules
