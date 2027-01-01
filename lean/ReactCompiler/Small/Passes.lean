import ReactCompiler.Flow.Rules
import ReactCompiler.Small.Examples

/-!
# What the rules ask of a pass

`Rules.Kept.pass` says that the rules come through a pass, when what each instruction is for React stays the same, and when the old program never stops. Without either of the two it would be
wrong: here is a program for each.
-/

namespace ReactCompiler.Small

open Code Tree Rules Blocks

/-! ## Programs that never stop -/

section
variable (P : Prog)

/-- All runs from here come to an end after at most so many steps, and none of them stops. -/
def goesOn : Nat → SState → Bool
  | 0, _ => false
  | n + 1, x => (match step P x.1 with | .stopped => false | _ => true) && ((writes P x.1).filter (leaves x.2 x.1)).all (fun c => goesOn n (c, x.2.after x.1)) && (reuses x).all (goesOn n)

variable {P}

theorem goesOn_never {n : Nat} {g : Going} (h : goesOn P n (begin_ g) = true) : NeverStops P (⟨.instr g, []⟩, .none mem) := by
  intro Y hY
  have : ∃ n x, SState.real x = Y ∧ goesOn P n x = true := by
    induction hY with
    | here => exact ⟨n, begin_ g, begin_real g, h⟩
    | more _ hs ih =>
      obtain ⟨n, x, rfl, hx⟩ := ih
      rcases nexts P hs with rfl | ⟨c, hc, hl, _, rfl⟩ | ⟨x', hx', rfl⟩
      · exact ⟨n, x, rfl, hx⟩
      all_goals
        cases n with
        | zero => cases hx
        | succ n =>
          simp only [goesOn, Bool.and_eq_true] at hx
          first
            | exact ⟨n, _, rfl, List.all_eq_true.1 hx.1.2 c (List.mem_filter.2 ⟨hc, hl⟩)⟩
            | exact ⟨n, _, rfl, List.all_eq_true.1 hx.2 x' hx'⟩
  obtain ⟨n, x, rfl, hx⟩ := this
  cases n with
  | zero => cases hx
  | succ n =>
    simp only [goesOn, Bool.and_eq_true] at hx
    intro hs
    have hs : step P x.1 = .stopped := hs
    rw [hs] at hx
    cases hx.1.1

end

namespace Examples

theorem starts : mem.Starts := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-- Someone who breaks a rule doesn't keep them all. -/
theorem Needs.not_kept {E : Example} {r : Rule} (h : Needs E r) : ¬Kept E.program E.roleOf foot E.render E.react user := fun K => h.breaks (K r)

/-- `f(a)` is a call here, and not something that computes. -/
def computesNot : Example := { computes with role := usual }

theorem computesNot_kept : Kept computesNot.program computesNot.roleOf foot computesNot.render computesNot.react user := fun r => says (rs := rules) (by decide +kernel) (mem_rules r)

/-- The same program, which keeps all rules, and somebody who takes `f(a)` for something that computes: then it doesn't keep them. So that isn't a pass. -/
theorem roles_stay (sims : ∀ f, Simulates (.equal starts) (pairing foot (computesNot.roleOf f) (computes.roleOf f)) (computesNot.program f) (computes.program f)) : False :=
  computes_needed.not_kept (Kept.pass sims footing_lawful (goesOn_never (n := 400) (by decide +kernel)) computesNot_kept)

/-- Each function gives a variable that has no value, and nothing is known of what comes then. -/
def unset : Prog := fun _ => fn [] [ret 0]

/-- So every other function goes along with it. -/
def unset_simulates (J : Pairing (Tree.form lang) (Tree.form lang)) (f : Nat) (b : Tree.Function Op Unit) :
    Simulates (.equal starts) J (F := Tree.form lang) (G := Tree.form lang) (unset f) b where
  At _ _ p _ := p = (Tree.form lang).enter (unset f) []
  Waits _ _ _ _ := False
  enter _ := ⟨0, rfl⟩
  after h := h.elim
  later h := h.elim
  swaps h _ := by cases h; exact congrArg (Tree.At.inside _ _) (funext fun _ => rfl)
  swapsWaiting h := h.elim
  turn h _ := by cases h; exact .stops .here (.inl rfl)

/-- It keeps all rules, and a program that goes along with it breaks one. So the old program must never stop. -/
theorem never_stops : Kept unset looks.roleOf foot looks.render looks.react user ∧
    Nonempty (∀ f, Simulates (.equal starts) (pairing foot (looks.roleOf f) (looks.roleOf f)) (F := Tree.form lang) (G := Tree.form lang) (unset f) (looks.program f)) ∧
    ¬Kept looks.program looks.roleOf foot looks.render looks.react user :=
  ⟨fun r => explore_says (P := unset) (who := .zero) (fuel := 400) (n := 400) (rules := rules) (by decide +kernel) (mem_rules r), ⟨fun f => unset_simulates _ f _⟩, looks_needed.not_kept⟩

end Examples

end ReactCompiler.Small
