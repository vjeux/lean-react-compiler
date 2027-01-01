import Tests.Original.Look
import ReactCompiler.Choose.InferReactivePlaces
import ReactCompiler.Choose.MemoizeFbtAndMacroOperandsInSameScope
import ReactCompiler.Choose.PropagateScopeDependenciesHIR
import ReactCompiler.Choose.PruneNonEscapingScopes
import ReactCompiler.Choose.PruneNonReactiveDependencies
import ReactCompiler.Choose.PruneUnusedScopes
import ReactCompiler.Choose.MergeReactiveScopesThatInvalidateTogether
import ReactCompiler.Choose.PruneAlwaysInvalidatingScopes

/-!
# How often a pass comes to the same as the original

spec 002 FR1. Each pass gets what the original has before it, and its result is compared with what the original has after it.
-/

namespace Tests.Original

open ReactCompiler ReactCompiler.Choose

structure Count where
  inputs : Nat := 0
  same : Nat := 0
  /-- What is different, and where. -/
  others : List (String × String) := []

abbrev Counts := Std.TreeMap String Count

def Counts.note (c : Counts) (pass file : String) (result : Except String Unit) : Counts :=
  let n := c.getD pass {}
  c.insert pass { inputs := n.inputs + 1, same := n.same + (if result.isOk then 1 else 0), others := match result with | .ok _ => n.others | .error e => (e, file) :: n.others }

def samePlaces (ours theirs : List Place) : Except String Unit := do
  for (x, y) in ours.zip theirs do if x.id != y.id || x.effect != y.effect then throw s!"{x.id} {effectText x.effect}, and {y.id} {effectText y.effect} there"
  if ours.length != theirs.length then throw s!"{ours.length} places, and {theirs.length} there"

/-- The same instructions, with the same effects of their places. -/
def sameFunction (ours theirs : Function) : Except String Unit := do
  if ours.blocks.length != theirs.blocks.length then throw s!"{ours.blocks.length} blocks, and {theirs.blocks.length} there"
  for (a, b) in ours.blocks.zip theirs.blocks do
    for (i, j) in a.instrs.zip b.instrs do
      if i.id != j.id then throw s!"the instruction {i.id}, and {j.id} there"
      let (xs, ys) := (i.writes ++ i.action.reads, j.writes ++ j.action.reads)
      -- the original takes names that nobody uses out of a pattern, and out of what a function captures
      let xs := if look i matches .pattern .. | .function _ | .objectMethod _ then xs.filter fun x => ys.any (·.id = x.id) else xs
      if let .error e := samePlaces xs ys then throw s!"instruction {i.id}: {e}"
    if a.instrs.length != b.instrs.length then throw s!"{a.instrs.length} instructions in the block {a.id}, and {b.instrs.length} there"
    if let .error e := samePlaces a.last.places b.last.places then throw s!"end of block {a.id}: {e}"

def sameEffects (s : Stage) (f : Function) (theirs : Effects) (ours : Doings) : Except String Unit := do
  let same (i : Nat) (es : List Fx) : Except String Unit := do
    let text (es : List String) := "; ".intercalate (es.map s.known)
    let (a, b) := (text (es.map fxText), text (theirs.getD i []))
    if a != b then throw s!"instruction {i} does {a}, and {b} there"
  for b in f.blocks do
    for i in b.instrs do same i.id (ours.get i)
    if !(b.last matches .return ..) then same b.lastId (ours.last b)

def sameRanges (s : Stage) (theirs : Function) (ours : Std.TreeMap Nat Range) : Except String Unit := do
  for x in theirs.places do
    let some v := s.vars[x.id]? | throw s!"{x.id} isn't there"
    let r : Range := ours.getD x.id ⟨0, 0⟩
    if r.first != v.first || r.stop != v.stop then throw s!"{x.id} can change from {r.first} to {r.stop}, and from {v.first} to {v.stop} there"

/-- The same variables are marked where somebody reads them. -/
def sameReactive (C : Context Op Ask) (theirs : Function) (ours : Std.TreeSet Nat) : Except String Unit := do
  for b in theirs.blocks do
    for x in b.instrs.flatMap (reads C {}) ++ b.last.operands do
      if x.reactive != ours.contains x.id then throw s!"{x.id} {if x.reactive then "can change there" else "can change"}"

/-- The same variables are in the same scopes, whatever numbers these have, and with the same instructions. -/
def sameScopes (s : Stage) (theirs : Function) (ours : Scopes) : Except String Unit := do
  let ranges : Std.TreeMap Nat Range := .ofList (s.scopes.map fun (c, a, b) => (c, (⟨a, b⟩ : Range)))
  let mut names : Std.TreeMap Nat Nat := {}
  let mut back : Std.TreeMap Nat Nat := {}
  for x in theirs.places do
    match (s.vars[x.id]?).bind Variable.scope, ours.of[x.id]? with
    | none, none => pure ()
    | some c, none => throw s!"{x.id} is in the scope {c} there"
    | none, some d => throw s!"{x.id} is in the scope {d}"
    | some c, some d =>
      if names.getD c d != d || back.getD d c != c then throw s!"{x.id} is in the scope {d}, and {c} there"
      names := names.insert c d
      back := back.insert d c
      let (r, q) := (ours.ranges.getD d ⟨0, 0⟩, ranges.getD c ⟨0, 0⟩)
      if r != q then throw s!"the scope of {x.id} goes from {r.first} to {r.stop}, and from {q.first} to {q.stop} there"

def scopeText (s : Scope Ask) : String :=
  let path (d : Dependency) : String := s!"{d.place.id}" ++ String.join (d.path.map fun p => (if p.optional then "?." else ".") ++ match p.property with | .name n => n | .index n => toString n)
  s!"scope {s.id} reads {" ".intercalate (s.dependencies.map path)} makes {" ".intercalate (s.declarations.map fun (x, c) => s!"{x.id}@{c}")} writes {" ".intercalate (s.reassignments.map fun x => toString x.id)}"

/-- The scopes of a tree and the numbers of its instructions, in order. The original leaves out the ones that are given up because nobody needs what they make. -/
partial def treeText (ss : List (Tree.Stmt Op Ask)) : List String := ss.flatMap fun
  | .instr i => [toString i.id]
  | .scope s body => [scopeText s ++ " {"] ++ treeText body ++ ["}"]
  | .prunedScope s body => if s.declarations.isEmpty && s.reassignments.isEmpty then treeText body else ["pruned " ++ scopeText s ++ " {"] ++ treeText body ++ ["}"]
  | .terminal t _ n _ => [s!"{n} ("] ++ ((inside (fun _ => pure ()) (fun _ => pure ()) (fun b => do
      modify (· ++ treeText b)
      return b) t : StateM (List String) _).run []).2 ++ [")"]

def difference : List String → List String → String
  | a :: as, b :: bs => if a = b then difference as bs else s!"{a}, and {b} there"
  | [], b :: _ => s!"nothing, and {b} there"
  | a :: _, [] => s!"{a}, and nothing there"
  | [], [] => ""

/-- The passes on trees. -/
def trees (config : Config) (types : Types) : List (String × String × (Stage → TreeFunction → TreeFunction)) := [
  ("pruneNonEscapingScopes", "PruneNonEscapingScopes", fun s f => pruneNonEscapingScopes config s.context types s.scopeTable f),
  ("pruneNonReactiveDependencies", "PruneNonReactiveDependencies", fun s f => pruneNonReactiveDependencies s.context types (treeReactive f) f),
  ("pruneUnusedScopes", "PruneUnusedScopes", fun _ f => pruneUnusedScopes f),
  ("mergeReactiveScopesThatInvalidateTogether", "MergeReactiveScopesThatInvalidateTogether", fun s f => mergeReactiveScopesThatInvalidateTogether s.context types f),
  ("pruneAlwaysInvalidatingScopes", "PruneAlwaysInvalidatingScopes", fun s f => pruneAlwaysInvalidatingScopes s.context f)]
where treeReactive (f : TreeFunction) : Std.TreeSet Nat := .ofList ((Tree.Stmt.allPlaces f.body).filterMap fun x => if x.reactive then some x.id else none)

def all (config : Config) (file : String) (stages : List Stage) (c : Counts) : Counts := Id.run do
  let mut c := c
  let stage (name : String) : Option Stage := stages.find? (·.name == name)
  let pair (name : String) : Option (Stage × Stage) := (stages.zip stages.tail).find? (·.2.name == name)
  let types : Option Types := do
    let s ← stage "ConstantPropagation"
    (inferTypes config s.context s.next (← s.functions[s.main]?)).toOption
  if let some (before, after) := pair "InferTypes" then if let some f := before.functions[before.main]? then
    c := c.note "inferTypes" file do
      let t ← inferTypes config before.context before.next f
      -- the original says nothing of a parameter that nobody uses
      for x in after.functions.toList.flatMap fun (_, f) => f.blocks.flatMap fun b => b.phis.map Graph.Phi.place ++ b.instrs.flatMap fun i => i.writes ++ i.action.reads do
        let ours := typeText t (t.get x)
        let theirs := (after.vars[x.id]?.map Variable.type).getD ""
        if ours != theirs then throw s!"{x.id} is {ours}, and {theirs} there"
  let some types := types | return c
  for (pass, name, run) in trees config types do
    if let some (before, after) := pair name then if let some f := before.tree then if let some theirs := after.tree then
      c := c.note pass file do
        let (a, b) := (treeText (run before f).body, treeText theirs.body)
        if a != b then throw (difference a b)
  if let some (before, after) := pair "PropagateScopeDependenciesHIR" then if let some f := before.functions[before.main]? then if let some theirs := after.functions[after.main]? then
    c := c.note "propagateScopeDependenciesHIR" file do
      let ours := propagateScopeDependenciesHIR config before.context types {} before.scopeTable before.reactive f
      for (a, b) in ours.blocks.zip theirs.blocks do match a.last, b.last with
        | .scope s .., .scope t .. | .prunedScope s .., .prunedScope t .. => if scopeText s != scopeText t then throw s!"{scopeText s}, and {scopeText t} there"
        | _, _ => pure ()
  if let some (before, after) := pair "AnalyseFunctions" then if let some f := before.functions[before.main]? then
    let inners := analyseFunctions config before.context types f {} before.next
    c := c.note "analyseFunctions" file do
      let (inners, _) ← inners
      for (n, theirs) in after.functions.toList do
        if n = after.main then continue
        let some ours := inners[n]? | throw s!"{n} isn't there"
        let calls (es : List String) := "; ".intercalate (es.map after.known)
        let (a, b) := (calls (ours.effects.map fxText), calls (after.calls.getD n []))
        if a != b then throw s!"a call of {n} does {a}, and {b} there"
        -- what it does with a variable is said again of the function that makes it
        if ours.context.map Place.id != theirs.context.map Place.id then throw s!"function {n} captures {ours.context.map Place.id}, and {theirs.context.map Place.id} there"
        if let .error e := sameFunction ours.graph theirs then throw s!"function {n}: {e}"
    if let some (_, after) := pair "InferMutationAliasingEffects" then
      let effects := do
        let (inners, next) ← inners
        inferMutationAliasingEffects config before.context types false next inners f
      c := c.note "inferMutationAliasingEffects" file do
        let (effects, _) ← effects
        sameEffects after f (after.effects.getD after.main {}) effects
      if let some (before, after) := pair "InferMutationAliasingRanges" then if let some g := before.functions[before.main]? then if let some theirs := after.functions[after.main]? then
        c := c.note "inferMutationAliasingRanges" file do
          let (effects, inners, _) ← effects
          let (g, ranges, _) ← inferMutationAliasingRanges before.context types inners false effects {} g
          sameRanges after theirs ranges
          sameFunction g theirs
        let ranged := do
          let (effects, inners, _) ← effects
          let (g, ranges, _) ← inferMutationAliasingRanges before.context types inners false effects {} g
          return (inners, g, ranges)
        if let some (before, after) := pair "InferReactivePlaces" then if let some theirs := after.functions[after.main]? then
          c := c.note "inferReactivePlaces" file do
            let (inners, g, ranges) ← ranged
            sameReactive after.context theirs (inferReactivePlaces before.context types inners ranges g)
        if let some (before, after) := pair "InferReactiveScopeVariables" then if let some theirs := after.functions[after.main]? then
          let scopes := do
            let (inners, g, ranges) ← ranged
            inferReactiveScopeVariables before.context types inners ranges 1 g
          c := c.note "inferReactiveScopeVariables" file do sameScopes after theirs (← scopes)
          if let some (before, after) := pair "MemoizeFbtAndMacroOperandsInSameScope" then if let some theirs := after.functions[after.main]? then
            c := c.note "memoizeFbtAndMacroOperandsInSameScope" file do
              let (inners, g, ranges) ← ranged
              sameScopes after theirs (memoizeFbtAndMacroOperandsInSameScope config before.context inners ranges g (← scopes))
  return c

def main (dir : String) (only : Option String) (most : Nat) : IO UInt32 := do
  let mut counts : Counts := {}
  let names := ((← System.FilePath.readDir dir).toList.map (·.fileName)).mergeSort
  for name in names do
    if let some o := only then if !name.startsWith o then continue
    match file (← IO.FS.readFile (System.FilePath.mk dir / name)) with
    | .error e => IO.println s!"{name}: {e}"
    | .ok (functions, options) => for stages in functions do counts := all (configOf options) name stages counts
  for (pass, c) in counts.toList do
    IO.println s!"{pass}: {c.inputs} inputs, {c.same} the same"
    for (why, file) in c.others.reverse.take most do IO.println s!"  {file}: {why}"
  return 0

end Tests.Original
