import ReactCompiler.Flow.Live
import ReactCompiler.Flow.Itself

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

/-- What is known is right in equal worlds without objects, too. -/
theorem Known.Lawful.none {N : Known M} {mem : Memory M} {hm : mem.Starts} (hN : N.Lawful (.equal hm)) (world : M.Going → M.World) :
    N.Lawful (.none (Likeness.equal_lawful M) world) := by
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

/-- Two programs are correct with each other when each function simulates the other one, whatever world there is. -/
theorem Correct.of_simulates {F G : Form M} (hF : F.Maps) {P : Program F} {Q : Program G} {mem : Memory M} {L : Likeness M} (hL : L.Lawful) {K : Recalls L mem}
    (sims : ∀ f, Nonempty (Simulates K (P f) (Q f))) (sims' : ∀ world f, Nonempty (Simulates (.none hL world) (P f) (Q f))) : Correct mem L P Q := by
  refine ⟨?_, fun g => Simulates.covers hL (fun f => Classical.choice (sims f)) g⟩
  by_cases h : Nonempty M.World
  · exact Simulates.same hL hF (world := fun _ => Classical.choice h) fun f => Classical.choice (sims' _ f)
  · exact .no_world hL fun w => h ⟨w⟩

/-! ## Graphs -/

section
variable [DecidableEq M.Op] [DecidableEq M.Ask]

namespace Graph

/-- The search finds a way for the check to go through both functions, and the check goes through. -/
def agrees (N : Known M) (f g : Function M.Op M.Ask) : Bool := match Search.plan f.chart g.chart (hints f g) N with
  | .ok plan => plan.holds f.chart g.chart
  | .error _ => false

/-- The new function if it does the same, or else the old one. -/
def checked (N : Known M) (old new : Function M.Op M.Ask) : Function M.Op M.Ask := if agrees N old new then new else old

theorem checked_simulates {L : Likeness M} (hL : L.Lawful) {mem : Memory M} {K : Recalls L mem} {N : Known M} (hN : N.Lawful K) (old new : Function M.Op M.Ask) :
    Nonempty (Simulates K (F := form M) (G := form M) old (checked N old new)) := by
  unfold checked
  split
  · rename_i h
    unfold agrees at h
    split at h
    · exact ⟨old.draws.simulates new.draws (Plan.simulates hL hN h)⟩
    · cases h
  · exact ⟨old.itself hL⟩

/-- Whatever the new functions are, the program does the same with those that pass the check. -/
theorem checked_correct {mem : Memory M} {hm : mem.Starts} {N : Known M} (hN : N.Lawful (.equal hm)) (P : Program (form M)) (new : M.Fn → Function M.Op M.Ask) :
    Correct mem (.equal M) P (G := form M) fun f => checked N (P f) (new f) :=
  .of_simulates (form_maps M) (Likeness.equal_lawful M) (K := .equal hm) (fun f => checked_simulates (Likeness.equal_lawful M) hN (P f) (new f))
    fun world f => checked_simulates (Likeness.equal_lawful M) (hN.none world) (P f) (new f)

end Graph

end

end ReactCompiler
