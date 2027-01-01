import ReactCompiler.Flow.EliminateRedundantPhi
import ReactCompiler.Flow.MergeConsecutiveBlocks

/-!
# constantPropagation

What is known when the program is compiled needs no work when it runs (`ConstantPropagation.ts`): `1 + 2` is `3`, and an `if` whose test is a constant goes one way only. What an instruction
gives for constants is up to `Known.gives`.

Three things are different from the original:

- A variable outside of the function is no constant. `let x = g; f(); use(x)` would read `g` after the call then, which could have written it.
- A nested function doesn't know the constants of the one around it. What is proved of a function holds wherever it's called, with any values for what it captures.
- `x++` isn't evaluated.
-/

namespace ReactCompiler

namespace ConstantPropagation

open Graph

variable {M : Meaning} (N : Known M)

abbrev Constants (N : Known M) := Std.TreeMap Nat N.Const

/-- The constant that a phi gets on all ways. -/
def ofPhi (cs : Constants N) (φ : Phi) : Option N.Const := match φ.operands with
  | [] => none
  | (_, x) :: more => do
    let c ← cs[x.id]?
    if more.all fun (_, y) => cs[y.id]? = some c then some c else none

/-- The instruction with what is known of it. -/
def instr (cs : Constants N) (i : Instr M.Op) : Constants N × Instr M.Op :=
  let constant (c : N.Const) (i : Instr M.Op) : Constants N × Instr M.Op := (cs.insert i.lvalue.id c, match N.literal c with
    | some o => { i with action := .op o [] }
    | none => i)
  match i.action with
  | .load y => match cs[y.id]? with
    | some c => constant c i
    | none => (cs, i)
  | .store _ x y => match cs[y.id]? with
    | some c => ((cs.insert x.id c).insert i.lvalue.id c, i)
    | none => (cs, i)
  | .declare .. => (cs, i)
  | .op o args k targets =>
    let known := args.map fun x => cs[x.id]?
    match if targets.isEmpty then N.gives o known else none with
    | some c => constant c i
    | none => match N.turns o known with
      | some (o, keep) => (cs, { i with action := .op o (picks keep args) k targets })
      | none => (cs, i)

/-- One round through the blocks. It says whether some test is known now. -/
def round (cs : Constants N) (blocks : List (Block M.Op M.Ask)) : Constants N × Bool × List (Block M.Op M.Ask) :=
  let (cs, changed, blocks) := blocks.foldl (init := (cs, false, ([] : List (Block M.Op M.Ask)))) fun (cs, changed, out) b =>
    let cs := b.phis.foldl (fun cs φ => match ofPhi N cs φ with
      | some c => cs.insert φ.place.id c
      | none => cs) cs
    -- The last value of a sequence stays where it is evaluated.
    let skipped := if b.kind = .sequence then b.instrs.length - 1 else b.instrs.length
    let (cs, instrs) := (b.instrs.take skipped).foldl (init := (cs, ([] : List (Instr M.Op)))) fun (cs, out) i => let (cs, i) := instr N cs i; (cs, i :: out)
    let b := { b with instrs := instrs.reverse ++ b.instrs.drop skipped }
    match b.last with
    | .if ask x yes no _ => match (cs[x.id]?).bind (N.answer ask) with
      | some answer => (cs, true, { b with last := .goto .break (if answer then yes else no) } :: out)
      | none => (cs, changed, b :: out)
    | _ => (cs, changed, b :: out)
  (cs, changed, blocks.reverse)

def rounds : Nat → Constants N → Function M.Op M.Ask → Function M.Op M.Ask
  | 0, _, f => f
  | n + 1, cs, f =>
    let (cs, changed, blocks) := round N cs f.blocks
    let f := { f with blocks }
    if changed then
      let f := f.cleanUp.markPredecessors
      let f := { f with blocks := f.blocks.map fun b => { b with phis := b.phis.map fun φ => { φ with operands := φ.operands.filter fun (p, _) => b.preds.contains p } } }
      rounds n cs (EliminateRedundantPhi.function 0 f.context f).1.mergeConsecutiveBlocks
    else f

/-- One function. `captured` are the variables that it captures, as they are outside of it. -/
def function (next : Nat) (captured : List Place) (f : Function M.Op M.Ask) : Function M.Op M.Ask × Nat :=
  (rounds N (f.blocks.length + 1) {} (EliminateRedundantPhi.function 0 captured f).1, next)

end ConstantPropagation

section
variable {M : Meaning} [DecidableEq M.Fn]

/-- A function and those within it, without the check. -/
def Family.constantPropagation (N : Known M) (nested : M.Op → Option M.Fn) (fs : Family M.Fn M.Op M.Ask) : Family M.Fn M.Op M.Ask := match fs with
  | [] => []
  | (main, f) :: _ => (Family.run nested (ConstantPropagation.function N) fs fs.length main f.context ([], 0)).1

variable [DecidableEq M.Op] [DecidableEq M.Ask]

/-- A function of the source with those within it, `members`, of which it is the first one. -/
def constantPropagation (N : Known M) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) : Program (Graph.form M) :=
  Graph.checkedFamily N false P (Family.constantPropagation N nested (members.map fun f => (f, P f)))

/-- spec 002 FR1 -/
theorem ConstantPropagation.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (nested : M.Op → Option M.Fn) (members : List M.Fn) (P : Program (Graph.form M)) :
    Correct mem L P (constantPropagation N nested members P) := Graph.checkedFamily_correct false hN P _

end

end ReactCompiler
