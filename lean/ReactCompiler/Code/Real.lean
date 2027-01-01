import Facts.Memory.Answers
import Facts.Memory.More
import Facts.Relate
import ReactCompiler.Code.Rules

/-!
# lean-web's own machine

`Setting` says what the theorems need of a machine. Here is one that has all of it (`Setting.exact`): lean-web's model of JavaScript with an engine's limits and time zones, and any program for it,
the standard with its algorithms above all. What is left to assume is about the host alone (`Host`), and `printing` is a host that keeps to it (spec 001 FR2).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine EcmaEngine Facts Facts.Memory

/-- A host that can't tell where the objects are, and has only those that it got. -/
structure Host (M : Model) where
  ops : HostOps M
  [holds : Holds ops.State]
  /-- The same state with the objects elsewhere. -/
  moved : Filling M.toSorts → ops.State → ops.State → Prop
  moved_on : ∀ {F : Filling M.toSorts} (s : ops.State), F.Pure → moved F s (Holds.on F.addr s)
  blind : ∀ {R : M.Store → M.Store → Prop} (F : Filling M.toSorts), F.Pure → Fills M F R → HostGoes ops ops (fun _ _ => Eq) F R fun _ _ => moved F
  keeps : Reach.HostKeeps ops

attribute [instance] Host.holds

/-- spec 001 FR2: the machine that lean-web runs, for a program of algorithms and a host. It takes each step of each algorithm. -/
def Setting.exact (p : Profile) (answers : EcmaEngine.Answers) [Exact.AnswersFilled answers] [Own answers] (P : Machine.Program) (host : Host (withAnswers p answers)) : Setting where
  M := withAnswers p answers
  P := P.plain
  plain := isPlain_plain P
  H := host.ops
  moved := Exact.Filled
  fills := Exact.fills p answers
  hostMoved := host.moved
  hostMoved_on s hF := host.moved_on s hF
  blind F hF := host.blind F hF (Exact.fills p answers F)
  cells := exact_cells p answers
  answers := answers_inside p answers
  keeps := host.keeps
  more := Facts.Memory.more p answers

/-! ## A host -/

/-- The name of its operation. -/
def write : AlgId := n%"HostPrint"

/-- The line that it is asked to write. -/
def lineOf {M : Model} (a : AlgId) : List (Value M) → Option M.Str
  | [.str line] => match Nat.beq a write with
    | true => some line
    | false => none
  | _ => none

theorem lineOf_on {M : Model} {F : Filling M.toSorts} (hF : F.Pure) (a : AlgId) (args : List (Value M)) : lineOf a (args.map F.val) = lineOf a args := by
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · rfl
  · rw [List.map_cons, List.map_nil, ← onVal_eq hF]; cases v <;> rfl
  · rw [List.map_cons, List.map_cons]; unfold lineOf; split <;> split <;> simp_all

/-- A host that writes lines, and can do nothing else. -/
def printingOps (M : Model) : HostOps M where
  State := List M.Str
  Choice := Empty
  op a args _ σ lines := match lineOf a args with
    | some line => .value .undefined σ (line :: lines)
    | none => .stop (.unsupported a)

instance (M : Model) : Holds (printingOps M).State := Holds.none (List M.Str)

def printing (M : Model) : Host M where
  ops := printingOps M
  moved _ := Eq
  moved_on _ _ := rfl
  blind {R} F hF _ := by
    rintro a args σ τ s _ k k' hR rfl
    show AnswersAlike _ F R _ (match lineOf a args with | some line => _ | none => _) (match lineOf a (args.map F.val) with | some line => _ | none => _)
    rw [lineOf_on hF]
    cases lineOf a args with
    | none => exact .stop fun _ => rfl
    | some line => exact .value (F := F) (v := .undefined) hR rfl
  keeps G a args k σ s hσ _ _ := by
    show G.HostAnswers σ (match lineOf a args with | some line => _ | none => _)
    cases lineOf a args with
    | none => trivial
    | some line => exact ⟨⟨hσ, .refl σ⟩, by rw [Reach.in_undefined]; trivial, fun _ h => by cases h⟩

end ReactCompiler.Code
