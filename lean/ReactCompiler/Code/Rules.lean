import ReactCompiler.Code.Known
import ReactCompiler.Code.Memory
import ReactCompiler.Flow.Rules

/-!
# What single instructions of JavaScript are for the rules

The passes leave instructions out, and put literals in the place of others. So that the Rules of React come through (`Rules.Kept.pass`), such an instruction has to end at once, and a new one may
look at nothing.
-/

namespace ReactCompiler.Code.Setting

open Ecma Ecma.Machine Facts Facts.Memory ReactCompiler.Rules

variable {S : Setting}

/-- An instruction that has its value at once looks at nothing. -/
theorem gives_sees (p : Primitive) (w : World S.M S.H) : S.footing.sees (fun _ => False) (w.running (Plan.gives p.value).frames) := by
  intro T W _ _ _ _ s h hg hs
  obtain ⟨hf, hc, hm⟩ := hg
  have hh : h = (world h).running (Plan.gives p.value).frames := by
    have : h.frames = (Plan.gives (p.value : Value S.M)).frames := by
      refine hf.trans ?_
      show (Holds.on s (Plan.gives p.value).frames : List (Frame S.M.toSorts)) = _
      rw [← frames_on]
      exact congrArg (fun v => (Plan.gives v).frames) (primitive_on p s)
    rw [← this]; rfl
  have hstep : S.meaning.step h = .ends (.value p.value) (world h) := by rw [hh]; exact step_gives p _
  rw [step_gives p w, hstep]
  have he : (End.value (p.value : Value S.M)) = (End.value (p.value : Value S.M)).map (S.memory.onValue s) := congrArg End.value (primitive_on p s).symm
  have := Footing.Steps.ends (F := S.worlds) (s := s) (V := W) (g := w.running (Plan.gives p.value).frames) (h := h) (s' := s) (e := .value (p.value : Value S.M)) (u := w) (w := world h)
    ⟨fun _ _ => rfl, fun _ h => absurd h.2 h.1, fun _ h => absurd h.2 h.1, hs.apart, fun _ _ _ => rfl⟩ ⟨fun r hr => hc r (hr.elim id fun h => absurd h.2 h.1), hm⟩
  exact (congrArg (fun e : End (Value S.M) => S.worlds.Steps s W (w.running (Plan.gives p.value).frames) h (.ends (.value p.value) w) (.ends e (world h))) he).mpr this

/-- It ends at once, and there is no object in its value. -/
theorem gives_atOnce {op : Op} {vs : List (Value S.M)} {p : Primitive} (h : op.plan vs = .gives p.value) : AtOnce (M := S.meaning) op vs p.value := fun w => by
  show S.meaning.step (w.running (op.plan vs).frames) = _
  rw [h]; exact step_gives p w

theorem primitive_only (p : Primitive) : Only S.memory.onValue (fun _ => False) (p.value : Value S.M) := value_only.2 fun r hr => by rw [primitive_refs] at hr; cases hr

end ReactCompiler.Code.Setting
