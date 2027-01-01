import Tests.Fixtures
import ReactCompiler.Flow.PruneMaybeThrows
import ReactCompiler.Flow.ConstantPropagation
import ReactCompiler.Flow.DeadCodeElimination
import ReactCompiler.Flow.PruneUnusedLabelsHIR
import ReactCompiler.Flow.BuildReactiveFunction
import ReactCompiler.Flow.PruneUnusedLabels
import ReactCompiler.Flow.Assert

/-!
# The passes of control flow, on real functions

spec 002 FR1. Each function of some modules becomes a graph, and goes through the passes one after the other. This counts how often a pass changes something, and how often the check refuses it,
or what it gives isn't well-formed.
-/

namespace Tests.Passes

open Facts.Syntax
open ReactCompiler ReactCompiler.Code

/-- The instructions without what they do, since only the algorithms are tried here. -/
@[reducible] def M : Meaning where
  Op := Op
  Value := Unit
  World := Unit
  Going := Unit
  Choice := Unit
  Fn := Fn
  Ask := Ask
  answer _ _ := true
  undefined := ()
  parts _ := []
  start _ _ _ := ()
  step _ := .stops
  back _ _ _ := ()

def known : Known M where
  Const := Primitive
  value _ := ()
  undefined := .undefined
  gives o _ := match o with
    | .primitive p => some p
    | _ => none
  idle o := o matches .primitive _ | .array _ | .object _ | .function .. | .objectMethod ..
  calm o := o matches .primitive _ | .array _ | .object _ | .function .. | .objectMethod ..
  answer
    | .always, _ => some true
    | .present, .undefined | .present, .null => some false
    | .present, _ => some true
    | _, _ => none
  turns _ _ := none
  literal p := some (.primitive p)

def nested : Op → Option Fn
  | .function f _ | .objectMethod f _ => some f
  | _ => none

abbrev Functions := Family Fn Op Ask

def each (g : Graph.Function Op Ask → Graph.Function Op Ask) (fs : Functions) : Functions := fs.map fun (f, x) => (f, g x)

/-- Each with its name, and whether it can leave out instructions. `named` says which variables have a name in the source. -/
def graphs (named : Nat → Bool) : List (String × Bool × (Functions → Functions)) := [
  ("pruneMaybeThrows", false, each (·.pruneMaybeThrows known.calm)),
  ("mergeConsecutiveBlocks", false, each (·.mergeConsecutiveBlocks)),
  ("enterSSA", false, Family.enterSSA nested),
  ("eliminateRedundantPhi", false, Family.eliminateRedundantPhi nested),
  ("constantPropagation", false, Family.constantPropagation known nested),
  ("deadCodeElimination", true, each (·.deadCodeElimination known.idle named)),
  ("pruneMaybeThrows again", false, each (·.pruneMaybeThrows known.calm)),
  ("pruneUnusedLabelsHIR", false, each (·.pruneUnusedLabelsHIR))]

structure Count where
  pass : String
  functions : Nat := 0
  changed : Nat := 0
  refused : List String := []

abbrev Counts := StateM (List Count)

/-- `result` says whether the pass changed the function, or is nothing when it was refused. -/
def note (pass name : String) (result : Option Bool) : Counts Unit := modify fun cs =>
  let add (c : Count) : Count := { c with functions := c.functions + 1, changed := c.changed + (if result = some true then 1 else 0), refused := if result.isNone then name :: c.refused else c.refused }
  if cs.any (·.pass == pass) then cs.map fun c => if c.pass == pass then add c else c else cs ++ [add { pass }]

def all (name : String) (l : Lowered) : Counts Unit := do
  let named (d : Nat) := (l.names.lookup d).isSome
  let mut fs : Functions := each (·.markPredecessors) (l.functions.filter (·.1 == l.main) ++ l.functions.filter (·.1 != l.main))
  -- the variable of a `declareContext` is where the one of the source is
  let places := fs.flatMap fun (_, f) => f.blocks.flatMap fun b => b.instrs.filterMap fun i => if i.action matches .op (.declareContext _) .. then some i.lvalue.decl else none
  let isNamed (d : Nat) := named d && !places.contains d
  for (_, f) in fs do note "lower" name (if f.isWellFormed isNamed then some true else none)
  for (pass, drops, run) in graphs named do
    let new := run fs
    let mut out := []
    for (f, old) in fs do
      let g := (new.lookup f).getD old
      let agrees := Graph.agrees known drops old g
      note pass name (if agrees && g.isWellFormed isNamed then some (old != g) else none)
      out := (f, if agrees then g else old) :: out
    fs := out.reverse
  for (_, g) in fs do
    match g.buildReactiveFunction named with
    | .error why => note "buildReactiveFunction" s!"{name}: {why}" none
    | .ok t =>
      let agrees := Tree.agreesWith known g t && t.isWellFormed
      note "buildReactiveFunction" name (if agrees then some true else none)
      if agrees then note "pruneUnusedLabels" name (if Tree.agrees known t t.pruneUnusedLabels then some (t != t.pruneUnusedLabels) else none)

def main (dir : String) : IO UInt32 := do
  let mut counts : List Count := []
  for f in ← Fixtures.files dir do
    let source ← IO.FS.readFile f
    let .ok m := Fixtures.read source | continue
    let outside := Entry.outside m
    let lowered (t : Top) : StateM (List (String × Lowered)) Func := do
      if Entry.isWanted (Fixtures.mode source) outside t then
        if let .ok l := lower t.func t.isExpr outside then modify ((t.name.getD "", l) :: ·)
      return t.func
    for (name, l) in ((eachTop lowered m).run []).2.reverse do
      counts := ((all s!"{f}: {name}" l).run counts).2
  for c in counts do
    IO.println s!"{c.pass}: {c.functions} functions, {c.changed} changed, {c.refused.length} refused"
    for name in c.refused.reverse do IO.println s!"  {name}"
  return if counts.all (·.refused.isEmpty) then 0 else 1

end Tests.Passes
