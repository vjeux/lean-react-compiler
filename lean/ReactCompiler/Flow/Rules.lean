import ReactCompiler.Flow.Simulation
import ReactCompiler.Rules

/-!
# The rules come through a pass

The Rules of React are about what people write, and the blocks are in what the passes have made of it. A rule speaks of each instruction on the way, so that a new function does the same as
the old one isn't enough: what their instructions are for React has to be the same, too (`Rules.pairing`).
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

end ReactCompiler.Rules
