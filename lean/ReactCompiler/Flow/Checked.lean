import ReactCompiler.Flow.Live
import ReactCompiler.Flow.Itself
import ReactCompiler.Flow.Either

/-!
# Passes whose result is checked

A pass gives some function for another one. When the check says that the two do the same, this is the new one, and otherwise the function stays as it was. So whatever the pass does, the
program does the same after it.
-/

namespace ReactCompiler

variable {M : Meaning}

/-- spec 002 FR1: what the new program `Q` does, the old one `P` does, as they are written and when objects are reused. -/
structure Correct (mem : Memory M) (L : Likeness M) {F G : Form M} (P : Program F) (Q : Program G) : Prop where
  same : Same L P Q
  covers : ∀ g, Covers L g (reusing mem P) (reusing mem Q)

theorem Correct.trans {mem : Memory M} {L : Likeness M} (hL : L.Lawful) {F G H : Form M} {P : Program F} {Q : Program G} {R : Program H} (h : Correct mem L P Q)
    (h' : Correct mem L Q R) : Correct mem L P R := ⟨h.same.trans hL h'.same, fun g => (h.covers g).trans hL (h'.covers g)⟩

/-! ## What is known of the instructions -/

/-- What is known is right for worlds that are alike by `L`: for programs as they are written, and when objects are reused. -/
structure Known.Right (N : Known M) (L : Likeness M) (mem : Memory M) : Prop where
  alike : L.Lawful
  reused : ∃ K : Recalls L mem, N.Lawful K
  written : ∀ world, N.Lawful (.none alike world)

/-- For equal worlds the first one is enough. -/
theorem Known.Lawful.right {N : Known M} {mem : Memory M} {hm : mem.Starts} (hN : N.Lawful (.equal hm)) : N.Right (.equal M) mem := by
  refine ⟨Likeness.equal_lawful M, ⟨_, hN⟩, fun world => ?_⟩
  have path {o : Past mem} {o' : Past (.none world)} {g h : M.Going} (hp : Path o g h) : Path o' g h := by
    induction hp with
    | here => exact .here
    | next hs _ _ ih => exact .next hs nofun ih
  have gives {w : M.World} {g : M.Going} {v : M.Value} (h : Gives mem w g v) : Gives (.none world) w g v := by
    induction h with
    | next hs _ _ ih => exact .next hs nofun ih
    | ends hs _ => exact .ends hs nofun
  refine ⟨hN.self, fun _ _ => rfl, hN.undefined, fun h hf => gives (hN.gives h hf), ?_, hN.calm, hN.answer, ?_⟩
  · intro op vs m u w o o' h hw
    obtain ⟨hw, hl⟩ := hw
    rcases hN.idle (o := .none mem) (o' := .none mem) h ⟨hw, rfl⟩ with ⟨g, v, u', n, hp, hs, _, hm, hw', _⟩ | ⟨g, hp, hs⟩
    · exact .inl ⟨g, v, u', n, path hp, hs, nofun, hm, hw', hl⟩
    · exact .inr ⟨g, path hp, hs⟩
  · intro op cs op' keep vs ws m u w o o' h hf hv hw
    obtain ⟨hw, hl⟩ := hw
    obtain ⟨n, g, k, h', hm, hp, hh, hg, _⟩ := hN.turns (o := .none mem) (o' := .none mem) h hf hv ⟨hw, rfl⟩
    exact ⟨n, g, k, h', hm, path hp, hh, hg, hl⟩

/-- That *undefined* is a value is right, whatever the meaning is. -/
theorem Known.nothing_right {L : Likeness M} (hL : L.Lawful) {mem : Memory M} (K : Recalls L mem) (hu : ∀ s, mem.onValue s M.undefined = M.undefined) : (Known.nothing M).Right L mem :=
  ⟨hL, ⟨K, nothing_lawful hL K hu⟩, fun _ => nothing_lawful hL _ fun _ => rfl⟩

/-! ## From one function to the program -/

theorem Vars.map_same (vars : Vars M) : (vars.map fun v => v) = vars := funext fun x => by cases h : vars x <;> simp [Vars.map, h]

theorem End.map_same {V : Type} (e : End V) : (e.map fun v => v) = e := by cases e <;> rfl

theorem Graph.form_maps (M : Meaning) : (Graph.form M).Maps := fun p => by
  cases p <;> simp only [Graph.form, Graph.At.map, Vars.map_same, End.map_same]

theorem Tree.form_maps (M : Meaning) : (Tree.form M).Maps := fun p => by
  cases p with
  | inside now =>
    simp only [Tree.form, Tree.At.map, Vars.map_same]
    cases now with
    | given short v => cases v <;> rfl
    | stmts | value => rfl
  | ends => simp only [Tree.form, Tree.At.map, End.map_same]
  | stops => rfl

/-- The new function `b` does the same as the old one `a`: the check said so, or it is the same one, maybe in another form. -/
inductive Agrees (N : Known M) {F G : Form M} (a : F.Body) (b : G.Body) : Prop where
  | checked {P Q : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq M.Op] [DecidableEq M.Ask] {c : Chart M.Op M.Ask P} {d : Chart M.Op M.Ask Q} (ha : c.Draws a) (hb : d.Draws b)
      (plan : Plan N P Q) (h : plan.holds c d = true)
  | itself {P : Type} {c : Chart M.Op M.Ask P} (ha : c.Draws a) (hb : c.Draws b)

theorem Agrees.simulates {N : Known M} {F G : Form M} {a : F.Body} {b : G.Body} (h : Agrees N a b) {L : Likeness M} (hL : L.Lawful) {mem : Memory M} {K : Recalls L mem} (hN : N.Lawful K) :
    Nonempty (Simulates K .any a b) := by
  cases h with
  | checked ha hb plan h => exact ⟨ha.simulates hb (Plan.simulates hL hN h)⟩
  | itself ha hb => exact ⟨ha.simulates hb (Chart.itself hL _)⟩

/-- Also in a program of which other functions have another form. -/
theorem Agrees.inr {N : Known M} {F G H : Form M} {a : F.Body} {b : G.Body} (h : Agrees N a b) : Agrees N a (G := H.either G) (.inr b) := by
  cases h with
  | checked ha hb plan h => exact .checked ha hb.inr plan h
  | itself ha hb => exact .itself ha hb.inr

theorem Agrees.inl_inr {N : Known M} {F G : Form M} {a b : G.Body} (h : Agrees N a b) : Agrees N (F := F.either G) (G := F.either G) (.inr a) (.inr b) := by
  cases h with
  | checked ha hb plan h => exact .checked ha.inr hb.inr plan h
  | itself ha hb => exact .itself ha.inr hb.inr

/-- Two programs do the same when each function agrees with the other one. -/
theorem Correct.of_agrees {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) {F G : Form M} (hF : F.Maps) {P : Program F} {Q : Program G} (h : ∀ f, Agrees N (P f) (Q f)) :
    Correct mem L P Q := by
  obtain ⟨hL, ⟨K, hK⟩, hN⟩ := hN
  refine ⟨?_, fun g => Simulates.covers hL (fun f => Classical.choice ((h f).simulates hL hK)) g⟩
  by_cases hw : Nonempty M.World
  · exact Simulates.same hL hF (world := fun _ => Classical.choice hw) fun f => Classical.choice ((h f).simulates hL (hN _))
  · exact .no_world hL fun w => hw ⟨w⟩

/-! ## Graphs -/

namespace Graph

variable [DecidableEq M.Op] [DecidableEq M.Ask] (N : Known M) (drops : Bool := false)

/-- The search finds a way for the check to go through both functions, and the check goes through. `drops` says whether instructions can be missing in the second one. -/
def agrees (f g : Function M.Op M.Ask) : Bool := match Search.plan f.chart g.chart (hints drops f g) N with
  | .ok plan => plan.holds f.chart g.chart
  | .error _ => false

/-- The new function if it does the same, or else the old one. -/
def checked (old new : Function M.Op M.Ask) : Function M.Op M.Ask := if agrees N drops old new then new else old

theorem agrees_agrees {f g : Function M.Op M.Ask} (h : agrees N drops f g = true) : Agrees N (F := form M) (G := form M) f g := by
  unfold agrees at h
  split at h
  · exact .checked f.draws g.draws _ h
  · cases h

theorem checked_agrees (old new : Function M.Op M.Ask) : Agrees N (F := form M) (G := form M) old (checked N drops old new) := by
  unfold checked
  split
  · rename_i h; exact agrees_agrees N drops h
  · exact .itself old.draws old.draws

variable {N}

/-- Whatever the new functions are, the program does the same with those that pass the check. -/
theorem checked_correct {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program (form M)) (new : M.Fn → Function M.Op M.Ask) :
    Correct mem L P (G := form M) fun f => checked N drops (P f) (new f) := .of_agrees hN (form_maps M) fun f => checked_agrees N drops (P f) (new f)

/-- Some functions are new ones. -/
def checkedFamily [DecidableEq M.Fn] (N : Known M) (drops : Bool) (P : Program (form M)) (new : List (M.Fn × Function M.Op M.Ask)) : Program (form M) := fun f => match new.lookup f with
  | some g => checked N drops (P f) g
  | none => P f

theorem checkedFamily_correct [DecidableEq M.Fn] {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program (form M)) (new : List (M.Fn × Function M.Op M.Ask)) :
    Correct mem L P (checkedFamily N drops P new) := .of_agrees hN (form_maps M) fun f => by
  unfold checkedFamily
  cases new.lookup f with
  | some g => exact checked_agrees N drops (P f) g
  | none => exact .itself (P f).draws (P f).draws

end Graph

end ReactCompiler
