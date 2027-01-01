import ReactCompiler.Flow.EnterSSA

/-!
# eliminateRedundantPhi

A phi that gets the same variable on all ways, or itself, is that variable (`EliminateRedundantPhi.ts`). It's left out, and the other one is used instead. In a function without loops that
takes one round through the blocks. With loops it goes on as long as it finds more.
-/

namespace ReactCompiler

namespace EliminateRedundantPhi

open Graph

variable {Op Ask : Type}

/-- Which variable is used instead of one that is gone. -/
abbrev Names := Std.TreeMap Nat Nat

def Names.get (names : Names) (x : Place) : Place := { x with id := names.getD x.id x.id }

/-- The only variable that a phi gets, beside itself. -/
def only (φ : Phi) : Option Nat := φ.operands.foldl (init := some none) (fun (found : Option (Option Nat)) (_, x) => do
  let y ← found
  if y = some x.id || x.id = φ.place.id then some y else if y.isSome then none else some (some x.id)) |>.join

def block (names : Names) (b : Block Op Ask) : Names × Block Op Ask :=
  let (names, phis) := b.phis.foldl (init := (names, ([] : List Phi))) fun (names, out) φ =>
    let φ := { φ with operands := φ.operands.map fun (p, x) => (p, names.get x) }
    match only φ with
    | some y => (names.insert φ.place.id y, out)
    | none => (names, φ :: out)
  (names, { b with
    phis := phis.reverse
    instrs := b.instrs.map fun i => { i with lvalue := names.get i.lvalue, action := (i.action.mapReads names.get).mapTargets names.get }
    last := b.last.mapPlaces names.get })

/-- Some block comes before one that goes to it. -/
def hasLoop (f : Function Op Ask) : Bool := (f.blocks.foldl (init := (false, ({} : Std.TreeSet Nat))) fun (found, seen) b => (found || b.preds.any (!seen.contains ·), seen.insert b.id)).1

def rounds (loops : Bool) : Nat → Names → List (Block Op Ask) → List (Block Op Ask)
  | 0, _, blocks => blocks
  | n + 1, names, blocks =>
    let (new, blocks) := blocks.foldl (init := (names, ([] : List (Block Op Ask)))) fun (names, out) b => let (names, b) := block names b; (names, b :: out)
    if loops && names.size < new.size then rounds loops n new blocks.reverse else blocks.reverse

/-- One function. `captured` are the variables that it captures, as they are outside of it. -/
def function (next : Nat) (captured : List Place) (f : Function Op Ask) : Function Op Ask × Nat :=
  let names : Names := (f.context.zip captured).foldl (fun m (x, y) => if x.id = y.id then m else m.insert x.id y.id) {}
  let phis := f.blocks.foldl (fun n b => n + b.phis.length) 0
  ({ f with context := f.context.map names.get, blocks := rounds (hasLoop f) (phis + 2) names f.blocks }, next)

end EliminateRedundantPhi

/-- A function and those within it, without the check. -/
def Family.eliminateRedundantPhi {Fn Op Ask : Type} [DecidableEq Fn] (nested : Op → Option Fn) (fs : Family Fn Op Ask) : Family Fn Op Ask := match fs with
  | [] => []
  | (main, f) :: _ => (Family.run nested EliminateRedundantPhi.function fs fs.length main f.context ([], 0)).1

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] [DecidableEq M.Fn]

/-- A function of the source with those within it, `members`, of which it is the first one. -/
def eliminateRedundantPhi (N : Knows M.Op M.Ask) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) : Program (Graph.form M) :=
  Graph.checkedFamily N false P (Family.eliminateRedundantPhi nested (members.map fun f => (f, P f)))

/-- spec 002 FR1 -/
theorem EliminateRedundantPhi.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) :
    Correct mem L P (eliminateRedundantPhi N nested members P) := Graph.checkedFamily_correct false hN P _

end

end ReactCompiler
