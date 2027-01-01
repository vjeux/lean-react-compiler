import ReactCompiler.Flow.PruneMaybeThrows
import ReactCompiler.Flow.ConstantPropagation
import ReactCompiler.Flow.DeadCodeElimination
import ReactCompiler.Flow.PruneUnusedLabelsHIR
import ReactCompiler.Flow.BuildReactiveScopeTerminalsHIR
import ReactCompiler.Flow.BuildReactiveFunction
import ReactCompiler.Flow.PruneUnusedLabels
import ReactCompiler.Flow.PropagateEarlyReturns
import ReactCompiler.Flow.FlattenScopes
import ReactCompiler.Flow.Assert
import ReactCompiler.Flow.RewriteInstructionKindsBasedOnReassignment
import ReactCompiler.Flow.PruneUnusedLValues
import ReactCompiler.Flow.ExtractScopeDeclarationsFromDestructuring
import ReactCompiler.Flow.StabilizeBlockIds
import ReactCompiler.Flow.Versions

/-!
# Wrong versions of the passes

`<Pass>.correct` would be worth little if it were true of any change. So here is a wrong version of each pass: what it gives for a small function, and that this does something else. Then the
check says no to it, and yes to what the pass itself gives.

The instructions are a few that are easy to follow: numbers, and a list of what was printed.
-/

namespace ReactCompiler.Wrong

open Graph
open Std (TreeMap)

inductive Op where
  | number (n : Nat)
  | print
  /-- Throws its argument. -/
  | fail
  | call (f : Nat)
deriving DecidableEq, Repr

inductive Ask where
  | truth | same
deriving DecidableEq, Repr

inductive Going where
  | does (op : Op) (args : List Nat) (printed : List Nat)
  | done (e : End Nat) (printed : List Nat)

@[reducible] def M : Meaning where
  Op := Op
  Value := Nat
  World := List Nat
  Going := Going
  Choice := Empty
  Fn := Nat
  Ask := Ask
  answer
    | .truth, [v] => v != 0
    | .same, [v, w] => v == w
    | _, _ => false
  undefined := 0
  parts v := [v, v, v + 1]
  start := .does
  step
    | .does (.number n) _ w => .ends (.value n) w
    | .does .print vs w => .ends (.value 0) (w ++ vs)
    | .does .fail vs w => .ends (.thrown (vs.headD 0)) w
    | .does (.call f) vs w => .calls f vs w
    | .done e w => .ends e w
  back _ := .done

/-- What is right to know of these instructions. -/
def knows : Knows Op Ask where
  Const := Nat
  undefined := 0
  gives o _ := match o with
    | .number n => some n
    | _ => none
  idle o := o matches .number _
  calm o := o matches .number _
  answer
    | .truth, n => some (n != 0)
    | .same, _ => none
  turns _ _ := none
  literal n := some (.number n)

/-! ## What a run comes to -/

inductive Result where
  | ended (e : End Nat) (printed : List Nat)
  | stopped
deriving DecidableEq

def run {F : Form M} (P : Program F) : Nat → Conf F → Option Result
  | 0, _ => none
  | n + 1, c => match step P c with
    | .next c => run P n c
    | .ended e w => some (.ended e w)
    | .stopped => some .stopped
    | .needs _ _ => none

theorem run_shows {F : Form M} {P : Program F} {n : Nat} {c : Conf F} {e : End Nat} {w : List Nat} (h : run P n c = some (.ended e w)) : Shows P c [] (.ended e w) := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    simp only [run] at h
    split at h
    · exact .next ‹_› (ih h)
    · cases h; exact .ended ‹_›
    · cases h
    · cases h

theorem run_only {F : Form M} {P : Program F} {n : Nat} {c : Conf F} {cs : List M.Choice} {r : Result} {e : End Nat} {w : List Nat} (h : run P n c = some r) (hs : Shows P c cs (.ended e w)) :
    r = .ended e w := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    simp only [run] at h
    cases hs with
    | ended hs => rw [hs] at h; cases h; rfl
    | next hs hr => rw [hs] at h; exact ih h hr
    | choice _ _ => rename_i x _ _ _ _ _; exact x.elim

/-- The function that is called with these arguments. -/
def call (F : Form M) (args : List Nat) : Conf F := ⟨.instr (.does (.call 0) args []), []⟩

/-- Two programs aren't the same when one call comes to something else. -/
theorem not_same {F G : Form M} {P : Program F} {Q : Program G} (args : List Nat) (n : Nat) {e : End Nat} {w : List Nat} {r : Result} (hP : run P n (call F args) = some (.ended e w))
    (hQ : run Q n (call G args) = some r) (h : r ≠ .ended e w) : ¬Same (.equal M) P Q := fun hs => by
  obtain ⟨_, s, hm, hq⟩ := (hs _ []).1 _ (run_shows hP)
  cases hm with
  | ended he hw => cases he.eq; cases hw; exact h (run_only hQ hq)

/-! ## The passes -/

abbrev Function := Graph.Function Op Ask

/-- A program of one function. -/
abbrev one (f : Function) : Program (Graph.form M) := fun _ => f

abbrev tree (f : Tree.Function Op Ask) : Program (Tree.form M) := fun _ => f

def v (id : Nat) (decl : Nat := id) : Place := { id, decl }
def i (x : Nat) (o : Op) (args : List Nat := []) : Instr Op := { id := x, lvalue := v x, action := .op o (args.map v) }

def eachBlock (g : Block Op Ask → Block Op Ask) (f : Function) : Function := { f with blocks := f.blocks.map g }

/-- `try { throw x } catch (e) { return e }; return 0`. -/
def throws : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [], last := .try 1 (some (v 2)) 3 4 },
    { id := 1, preds := [0], instrs := [i 5 .fail [1]], last := .maybeThrow 2 (some ⟨3, some (v 2)⟩) },
    { id := 2, preds := [1], instrs := [], last := .goto .try 4 },
    { id := 3, kind := .catch, preds := [1], instrs := [], last := .return .explicit (v 2) },
    { id := 4, preds := [2], instrs := [i 9 (.number 0)], last := .return .explicit (v 9) }]

/-- `pruneMaybeThrows` that takes every instruction for one that never throws. -/
def noHandlers : Function → Function := eachBlock fun b => match b.last with
  | .maybeThrow next _ => { b with last := .maybeThrow next none }
  | _ => b

example : ¬Same (.equal M) (one throws) (one (noHandlers throws)) := not_same [7] 20 (e := .value 7) (w := []) (by decide +kernel) (r := .ended (.thrown 7) []) (by decide +kernel) (by decide)
#guard !agrees knows false throws (noHandlers throws)
#guard agrees knows false throws (throws.pruneMaybeThrows knows.calm)

/-- `x = y; return x`, with a phi where the two blocks meet. -/
def copies : Function where
  params := [{ place := v 1 }, { place := v 2 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [], last := .goto .break 1 },
    { id := 1, preds := [0], phis := [{ place := v 1, operands := [(0, v 2)] }], instrs := [], last := .return .explicit (v 1) }]

/-- `mergeConsecutiveBlocks` that forgets the phis of the second block. -/
def forgets (f : Function) : Function := match f.blocks with
  | [a, b] => { f with blocks := [{ a with instrs := a.instrs ++ b.instrs, last := b.last }] }
  | _ => f

example : ¬Same (.equal M) (one copies) (one (forgets copies)) := not_same [7, 8] 20 (e := .value 8) (w := []) (by decide +kernel) (r := .ended (.value 7) []) (by decide +kernel) (by decide)
#guard !agrees knows false copies (forgets copies)
#guard agrees knows false copies copies.mergeConsecutiveBlocks

/-- `x = 2; if (y) x = 3; return x`. -/
def assigns : Function where
  params := [{ place := v 1 }, { place := v 4 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [], last := .if .truth (v 1) 1 2 2 },
    { id := 1, preds := [0], instrs := [i 5 (.number 3), { lvalue := v 6, action := .store .reassign (v 4) (v 5) }], last := .goto .break 2 },
    { id := 2, preds := [0, 1], instrs := [], last := .return .explicit (v 4) }]

/-- `enterSSA` without phis: each `x = …` writes a variable of its own, and nobody brings them together. -/
def noPhis : Function → Function := eachBlock fun b => { b with instrs := b.instrs.map fun i => { i with action := i.action.mapTargets fun x => { x with id := x.id + 100 * b.id } } }

/-- One function, without others in it. -/
def alone (pass : Family Nat Op Ask → Family Nat Op Ask) (f : Function) : Function := ((pass [(0, f)]).lookup 0).getD f

example : ¬Same (.equal M) (one assigns) (one (noPhis assigns)) := not_same [1, 2] 20 (e := .value 3) (w := []) (by decide +kernel) (r := .ended (.value 2) []) (by decide +kernel) (by decide)
#guard !agrees knows false assigns (noPhis assigns)
#guard agrees knows false assigns (alone (Family.enterSSA fun _ => none) assigns)

/-- The same function with a variable for each value. -/
def versions : Function where
  params := [{ place := v 1 }, { place := v 4 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [], last := .if .truth (v 1) 1 2 2 },
    { id := 1, preds := [0], instrs := [i 5 (.number 3), { lvalue := v 6, action := .store .reassign (v 7 4) (v 5) }], last := .goto .break 2 },
    { id := 2, preds := [0, 1], phis := [{ place := v 8 4, operands := [(0, v 4), (1, v 7 4)] }], instrs := [], last := .return .explicit (v 8 4) }]

/-- `eliminateRedundantPhi` that takes what comes on the first way. -/
def firstWay : Function → Function := eachBlock fun b =>
  let names := b.phis.filterMap fun φ => φ.operands.head?.map fun (_, x) => (φ.place.id, x)
  { b with phis := [], last := b.last.mapPlaces fun x => (names.lookup x.id).getD x }

example : ¬Same (.equal M) (one versions) (one (firstWay versions)) := not_same [1, 2] 20 (e := .value 3) (w := []) (by decide +kernel) (r := .ended (.value 2) []) (by decide +kernel) (by decide)
#guard !agrees knows false versions (firstWay versions)
#guard agrees knows false versions (alone (Family.eliminateRedundantPhi fun _ => none) versions)

/-- `if (0) print(x)`. -/
def never : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [i 2 (.number 0)], last := .if .truth (v 2) 1 2 2 },
    { id := 1, preds := [0], instrs := [i 3 .print [1]], last := .goto .break 2 },
    { id := 2, preds := [0, 1], instrs := [], last := .return .void (v 2) }]

/-- `constantPropagation` that takes every constant for true. -/
def always : Function → Function := eachBlock fun b => match b.last with
  | .if _ _ yes _ _ => { b with last := .goto .break yes }
  | _ => b

example : ¬Same (.equal M) (one never) (one (always never)) := not_same [7] 20 (e := .value 0) (w := []) (by decide +kernel) (r := .ended (.value 0) [7]) (by decide +kernel) (by decide)
#guard !agrees knows false never (always never)
#guard agrees knows false never (alone (Family.constantPropagation knows fun _ => none) never)
#guard (alone (Family.constantPropagation knows fun _ => none) never).blocks.length = 1

/-- `print(x)`. -/
def prints : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [{ id := 0, instrs := [i 2 .print [1], i 3 (.number 0)], last := .return .void (v 3) }]

/-- `deadCodeElimination` that leaves out every instruction whose value nobody uses. -/
def unused (f : Function) : Function :=
  let used := f.blocks.flatMap fun b => b.last.operands ++ b.instrs.flatMap (·.action.reads)
  eachBlock (fun b => { b with instrs := b.instrs.filter fun i => used.contains i.lvalue }) f

example : ¬Same (.equal M) (one prints) (one (unused prints)) := not_same [7] 20 (e := .value 0) (w := [7]) (by decide +kernel) (r := .ended (.value 0) []) (by decide +kernel) (by decide)
#guard !agrees knows true prints (unused prints)
#guard agrees knows true prints (prints.deadCodeElimination knows.idle fun _ => false)

/-- `a: { print(x) }`. -/
def labels : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [i 2 (.number 0)], last := .label 1 2 },
    { id := 1, preds := [0], instrs := [i 3 .print [1]], last := .goto .break 2 },
    { id := 2, preds := [1], instrs := [], last := .return .void (v 2) }]

/-- `pruneUnusedLabelsHIR` that leaves out the statement with its label. -/
def skips : Function → Function := eachBlock fun b => match b.last with
  | .label _ after => { b with last := .goto .break after }
  | _ => b

example : ¬Same (.equal M) (one labels) (one (skips labels)) := not_same [7] 20 (e := .value 0) (w := [7]) (by decide +kernel) (r := .ended (.value 0) []) (by decide +kernel) (by decide)
#guard !agrees knows false labels (skips labels)
#guard agrees knows false labels labels.pruneUnusedLabelsHIR

/-- `buildReactiveScopeTerminalsHIR` that cuts the block where something is thrown and forgets who handles it. The original does that. -/
def unhandled : Function → Function := eachBlock fun b => match b.last with
  | .maybeThrow next _ => { b with last := .goto .break next }
  | _ => b

example : ¬Same (.equal M) (one throws) (one (unhandled throws)) := not_same [7] 20 (e := .value 7) (w := []) (by decide +kernel) (r := .ended (.thrown 7) []) (by decide +kernel) (by decide)
#guard !agrees knows false throws (unhandled throws)
#guard match throws.numberInstructions.buildReactiveScopeTerminalsHIR [{ id := 0, first := 2, stop := 3 }] with
  | .ok g => agrees knows false throws g && g.blocks.any fun b => (b.last matches .scope ..)
  | .error _ => false

/-- `x = y; x = z`, and then it returns what `x` was before that. -/
def older : Function where
  params := [{ place := v 1 }, { place := v 2 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [{ id := 1, lvalue := v 3, action := .store .let (v 4 9) (v 1) }, { id := 2, lvalue := v 5, action := .store .reassign (v 6 9) (v 2) }],
      last := .return .explicit (v 4 9) }]

/-- `buildReactiveFunction` without its check. In the tree the two versions of `x` are one variable. -/
def newer : Tree.Function Op Ask where
  params := [{ place := v 1 }, { place := v 2 }]
  body := [
    .instr ⟨1, some (v 3), .action (.store .let (v 4 9) (v 1)), {}⟩,
    .instr ⟨2, some (v 5), .action (.store .reassign (v 6 9) (v 2)), {}⟩,
    .terminal (.return (v 4 9))]

example : ¬Same (.equal M) (one older) (tree newer) := not_same [7, 8] 20 (e := .value 7) (w := []) (by decide +kernel) (r := .ended (.value 8) []) (by decide +kernel) (by decide)
#guard (older.buildReactiveFunction fun _ => true) matches .ok _
#guard match older.buildReactiveFunction fun _ => true with | .ok t => t = newer && !Tree.agreesWith knows older t | .error _ => false
#guard match assigns.buildReactiveFunction fun _ => true with | .ok t => Tree.agreesWith knows assigns t | .error _ => false

/-- `a: { if (x) break a; print(x) }; return x`. -/
def jumps : Tree.Function Op Ask where
  params := [{ place := v 1 }]
  body := [
    .terminal (.label [.terminal (.if .truth (v 1) [.terminal (.break 5 .labeled)] none), .instr ⟨1, some (v 2), .action (.op .print [v 1]), {}⟩]) (some ⟨5, false⟩),
    .terminal (.return (v 1))]

/-- `pruneUnusedLabels` that takes every label away. -/
def unlabeled (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := f.body.map fun
  | .terminal t l id loc => .terminal t (l.map fun l => { l with implicit := true }) id loc
  | s => s }

example : ¬Same (.equal M) (tree jumps) (tree (unlabeled jumps)) := not_same [7] 20 (e := .value 7) (w := []) (by decide +kernel) (r := .stopped) (by decide +kernel) (by decide)
#guard !Tree.agrees knows jumps (unlabeled jumps)
#guard Tree.agrees knows jumps jumps.pruneUnusedLabels

/-- `{ if (x) return x }; return 0`, where the first part is remembered. -/
def returns : Tree.Function Op Ask where
  params := [{ place := v 1 }]
  body := [
    .scope { id := 0 } [.terminal (.if .truth (v 1) [.terminal (.return (v 1))] none)],
    .instr ⟨1, some (v 2), .action (.op (.number 0) []), {}⟩,
    .terminal (.return (v 2))]

/-- `propagateEarlyReturns` that leaves the block and doesn't return after it. -/
def leaves : Tree.Function Op Ask where
  params := [{ place := v 1 }]
  body := [
    .scope { id := 0 } [.terminal (.label [.terminal (.if .truth (v 1) [.terminal (.break 5 .labeled)] none)]) (some ⟨5, false⟩)],
    .instr ⟨1, some (v 2), .action (.op (.number 0) []), {}⟩,
    .terminal (.return (v 2))]

example : ¬Same (.equal M) (tree returns) (tree leaves) := not_same [7] 30 (e := .value 7) (w := []) (by decide +kernel) (r := .ended (.value 0) []) (by decide +kernel) (by decide)
#guard !Tree.agrees knows returns leaves
#guard Tree.agrees knows returns (returns.propagateEarlyReturns { ask := .truth, yes := .number 1, no := .number 0 })
#guard !Tree.agrees knows returns (returns.propagateEarlyReturns { ask := .truth, yes := .number 0, no := .number 0 })

/-- `{ print(x) }`, where that is a block that is remembered. -/
def remembers : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [i 2 (.number 0)], last := .scope { id := 0 } 1 2 },
    { id := 1, preds := [0], instrs := [i 3 .print [1], i 4 (.number 1)], last := .goto .break 2 },
    { id := 2, preds := [1], instrs := [], last := .return .void (v 2) }]

/-- `flattenReactiveLoopsHIR` and `flattenScopesWithHooksOrUseHIR` that leave out what is in the block. -/
def empties : Function → Function := eachBlock fun b => match b.last with
  | .scope _ _ after => { b with last := .goto .break after }
  | _ => b

example : ¬Same (.equal M) (one remembers) (one (empties remembers)) := not_same [7] 20 (e := .value 0) (w := [7]) (by decide +kernel) (r := .ended (.value 0) []) (by decide +kernel) (by decide)
#guard !agrees knows false remembers (empties remembers)
#guard agrees knows false remembers (remembers.flattenScopesWithHooksOrUseHIR fun i => i.id == 3)
#guard (remembers.flattenScopesWithHooksOrUseHIR fun i => i.id == 3).blocks.any fun b => (b.last matches .prunedScope ..)
#guard remembers.flattenReactiveLoopsHIR = remembers

/-- `x = 2; x = 3; return x`. -/
def twice : Function where
  entry := 0
  blocks := [
    { id := 0, instrs := [i 1 (.number 2), { id := 2, lvalue := v 2, action := .store .const (v 9) (v 1) }, i 3 (.number 3), { id := 4, lvalue := v 4, action := .store .const (v 9) (v 3) }],
      last := .return .explicit (v 9) }]

/-- `rewriteInstructionKindsBasedOnReassignment` that takes the second write for the declaration of another variable. -/
def another : Function → Function := eachBlock fun b => { b with instrs := b.instrs.map fun i => if i.id = 4 then { i with action := .store .const (v 19) (v 3) } else i }

example : ¬Same (.equal M) (one twice) (one (another twice)) := not_same [] 20 (e := .value 3) (w := []) (by decide +kernel) (r := .ended (.value 2) []) (by decide +kernel) (by decide)
#guard !agrees knows false twice (another twice)
#guard match twice.rewriteInstructionKindsBasedOnReassignment (· == 9) with
  | .ok f => agrees knows false twice f && (f.blocks.flatMap (·.instrs)).any (·.action = .store .let (v 9) (v 1)) && (f.blocks.flatMap (·.instrs)).any (·.action = .store .reassign (v 9) (v 3))
  | .error _ => false

/-- `return 5`. -/
def five : Tree.Function Op Ask where
  body := [.instr ⟨1, some (v 1), .action (.op (.number 5) []), {}⟩, .instr ⟨2, some (v 2), .action (.op .print [v 1]), {}⟩, .terminal (.return (v 1))]

/-- `pruneUnusedLValues` that takes away all of them. -/
def noLValues (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := f.body.map fun
  | .instr i => .instr { i with lvalue := none }
  | s => s }

example : ¬Same (.equal M) (tree five) (tree (noLValues five)) := not_same [] 20 (e := .value 5) (w := [5]) (by decide +kernel) (r := .stopped) (by decide +kernel) (by decide)
#guard !Tree.agrees knows five (noLValues five)
#guard Tree.agrees knows five (five.pruneUnusedLValues fun _ => false)
#guard (five.pruneUnusedLValues fun _ => false).body matches [.instr ⟨_, some _, _, _⟩, .instr ⟨_, none, _, _⟩, _]

/-- `{ const [a, b] = … }; return b`, where the first part is remembered, and so `b` is declared before it. -/
def pattern : Tree.Function Op Ask where
  params := [{ place := v 1 }]
  body := [
    .scope { id := 0, declarations := [(v 4, 0)] } [.instr ⟨1, some (v 2), .action (.op .print [v 1] .const [v 3, v 4]), {}⟩],
    .terminal (.return (v 4))]

/-- `extractScopeDeclarationsFromDestructuring` that writes the new variable and forgets `b`. -/
def forgetful (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := f.body.map fun
  | .scope s [.instr ⟨n, x, .action (.op o args kind [a, _]), loc⟩] => .scope s [.instr ⟨n, x, .action (.op o args kind [a, v 5]), loc⟩]
  | s => s }

example : ¬Same (.equal M) (tree pattern) (tree (forgetful pattern)) := not_same [7] 20 (e := .value 1) (w := [7]) (by decide +kernel) (r := .stopped) (by decide +kernel) (by decide)
#guard !Tree.agrees knows pattern (forgetful pattern)
#guard
  let (f, made) := pattern.extractScopeDeclarationsFromDestructuring (fun o => o == .print) 5
  Tree.agrees knows pattern f && made = [5] && f.body matches .scope _ [_, .instr ⟨_, none, .action (.store .reassign ..), _⟩] :: _

/-- `a: { b: { if (x) break a }; print(x) }; return x`. -/
def outer : Tree.Function Op Ask where
  params := [{ place := v 1 }]
  body := [
    .terminal (.label [
      .terminal (.label [.terminal (.if .truth (v 1) [.terminal (.break 5 .labeled)] none)]) (some ⟨6, false⟩),
      .instr ⟨1, some (v 2), .action (.op .print [v 1]), {}⟩]) (some ⟨5, false⟩),
    .terminal (.return (v 1))]

/-- `stabilizeBlockIds` that gives both labels the same number. -/
def sameLabel (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := f.body.map fun
  | .terminal (.label [.terminal (.label [.terminal (.if ask x _ no)]) _, s]) _ =>
    .terminal (.label [.terminal (.label [.terminal (.if ask x [.terminal (.break 0 .labeled)] no)]) (some ⟨0, false⟩), s]) (some ⟨0, false⟩)
  | s => s }

example : ¬Same (.equal M) (tree outer) (tree (sameLabel outer)) := not_same [7] 20 (e := .value 7) (w := []) (by decide +kernel) (r := .ended (.value 7) [7]) (by decide +kernel) (by decide)
#guard !Tree.agrees knows outer (sameLabel outer)
#guard Tree.agrees knows outer outer.stabilizeBlockIds
#guard outer.stabilizeBlockIds.body matches .terminal (.label (.terminal _ (some ⟨1, _⟩) :: _)) (some ⟨0, _⟩) :: _

/-! ## What isn't well-formed -/

#guard throws.isWellFormed fun _ => false
#guard !throws.isWellFormed fun x => x == 5
#guard !({ throws with blocks := throws.blocks.take 4 } : Function).assertTerminalSuccessorsExist.isOk
#guard !({ copies with blocks := copies.blocks.map fun b => { b with preds := [0] } } : Function).assertTerminalPredsExist.isOk
#guard !({ prints with blocks := prints.blocks.map fun b => { b with instrs := b.instrs ++ b.instrs } } : Function).isWellFormed fun _ => false
#guard (Range.assertNested [⟨4, 5⟩, ⟨2, 4⟩, ⟨1, 4⟩]).isOk
#guard !(Range.assertNested [⟨2, 5⟩, ⟨1, 4⟩]).isOk

#guard jumps.isWellFormed
#guard !(unlabeled jumps).isWellFormed
#guard !({ jumps with body := jumps.body ++ [.terminal (.break 5 .labeled)] } : Tree.Function Op Ask).isWellFormed

/-- Each scope with its instructions and its variables. -/
def scopes (ss : List (Nat × Range × List Nat)) : Scopes :=
  let of : TreeMap Nat Nat := .ofList (ss.flatMap fun (c, _, xs) => xs.map (·, c))
  { of, origin := of, ranges := .ofList (ss.map fun (c, r, _) => (c, r)) }

/-- The block ends before the instruction 2, which is a part of its scope. -/
def early : Tree.Function Op Ask where
  body := [
    .scope { id := 0 } [.instr ⟨1, some (v 1), .action (.op (.number 1) []), {}⟩],
    .instr ⟨2, some (v 2), .action (.op .print [v 1]), {}⟩]

#guard !(early.assertScopeInstructionsWithinScopes (scopes [(0, ⟨1, 3⟩, [1])])).isOk
#guard (early.assertScopeInstructionsWithinScopes (scopes [(0, ⟨1, 2⟩, [1])])).isOk

/-! ## All passes together -/

namespace Finish

/-- `print(1); return 0` -/
def before : Function where
  entry := 0
  blocks := [{ id := 0, instrs := [i 1 (.number 1), i 2 .print [1], i 3 (.number 0)], last := .return .void (v 3) }]

/-- Without the `print`. -/
def without : Function := { before with blocks := [{ id := 0, instrs := [i 1 (.number 1), i 3 (.number 0)], last := .return .void (v 3) }] }

def asTree (f : Function) : Tree.Function Op Ask := (f.buildReactiveFunction fun _ => false).toOption.getD { body := [] }

example : ¬Same (.equal M) (one before) (one without) := not_same [] 20 (e := .value 0) (w := [1]) (r := .ended (.value 0) []) (by decide +kernel) (by decide +kernel) (by decide)

def quiet (_ : Action Op) : Rules.Role := .computes

-- a wrong version is refused wherever it is on the way
#guard (finish knows quiet before [.graph "right" false before, .graph "wrong" false without, .tree "right" (asTree without)]).isNone
#guard (finish knows quiet before [.graph "right" false before, .tree "wrong" (asTree without)]).isNone
-- and the right ones come out
#guard match finish knows quiet before [.graph "right" false before, .tree "right" (asTree before)] with
  | some d => d.tree == asTree before
  | none => false

/-- The text that comes out, read again: all numbers are others. It prints `n`. -/
def said (n : Nat) : Function where
  entry := 7
  blocks := [{ id := 7, instrs := [i 21 (.number n), i 22 .print [21], i 23 (.number 0)], last := .return .void (v 23) }]

example : ¬Same (.equal M) (one before) (one (said 2)) := not_same [] 20 (e := .value 0) (w := [1]) (r := .ended (.value 0) [2]) (by decide +kernel) (by decide +kernel) (by decide)
-- a text that says the same comes after the tree, and no other one
#guard match finish knows quiet before [.tree "right" (asTree before), .again (said 1), .tree "the text" (asTree (said 1))] with
  | some d => d.tree == asTree (said 1)
  | none => false
#guard (finish knows quiet before [.tree "right" (asTree before), .again (said 2), .tree "the text" (asTree (said 2))]).isNone
#guard (finish knows quiet before [.tree "right" (asTree before), .again (said 1), .tree "the text" (asTree (said 2))]).isNone

/-- The same function with a number that nobody uses. -/
def more : Function := { before with blocks := [{ id := 0, instrs := [i 1 (.number 1), i 2 .print [1], i 4 (.number 2), i 3 (.number 0)], last := .return .void (v 3) }] }

/-- A number is something else for React. -/
def numbers (r : Rules.Role) : Action Op → Rules.Role
  | .op (.number _) .. => r
  | _ => .calls

-- it does the same, but only what computes something can be new
#guard (finish knows (numbers .computes) before [.graph "right" false more, .tree "right" (asTree more)]).isSome
#guard (finish knows (numbers .reads) before [.graph "right" false more, .tree "right" (asTree more)]).isNone
-- and no hook can be left out
#guard (finish knows (numbers .computes) more [.graph "right" true before, .tree "right" (asTree before)]).isSome
#guard (finish knows (numbers .hook) more [.graph "right" true before, .tree "right" (asTree before)]).isNone

/-- The same function with another number for its variable. -/
def renamed : Function := { before with blocks := [{ id := 0, instrs := [i 5 (.number 1), i 2 .print [5], i 3 (.number 0)], last := .return .void (v 3) }] }

/-- `print` is a hook when it gets the variable 1. -/
def first : Action Op → Rules.Role
  | .op .print [x] .. => if x.decl = 1 then .hook else .calls
  | _ => .computes

-- two instructions that go together have to be the same for React
#guard (finish knows quiet before [.graph "right" false renamed, .tree "right" (asTree renamed)]).isSome
#guard (finish knows first before [.graph "right" false renamed, .tree "right" (asTree renamed)]).isNone

end Finish

/-! ## Which instructions are to be remembered -/

/-- `x = …; if (y) { print(x) }; return 0`, where `x` changes until it's printed. -/
def half : Function where
  params := [{ place := v 1 }]
  entry := 0
  blocks := [
    { id := 0, instrs := [{ i 2 (.number 1) with id := 1 }], last := .if .truth (v 1) 1 2 2, lastId := 2 },
    { id := 1, preds := [0], instrs := [{ i 3 .print [2] with id := 3 }, { i 4 (.number 0) with id := 4 }], last := .goto .break 2, lastId := 5 },
    { id := 2, preds := [0, 1], instrs := [{ i 5 (.number 0) with id := 6 }], last := .return .void (v 5), lastId := 7 }]

-- the scope ends after the `if`, and not in it
#guard match (scopes [(0, ⟨1, 4⟩, [2])]).alignReactiveScopesToBlockScopesHIR half with
  | .ok s => s.ranges[0]? = some ⟨1, 6⟩
  | .error _ => false

-- two scopes that overlap become one
#guard
  let s := (scopes [(0, ⟨1, 4⟩, [2]), (1, ⟨3, 5⟩, [3])]).mergeOverlappingReactiveScopesHIR (fun _ _ => false) half
  s.of[3]? = some 0 && s.ranges[0]? = some ⟨1, 5⟩

end ReactCompiler.Wrong
