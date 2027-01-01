import ReactCompiler.Blocks.Propose
import ReactCompiler.Choose.AnalyseFunctions
import ReactCompiler.Choose.InferReactivePlaces
import ReactCompiler.Choose.JavaScript
import ReactCompiler.Choose.MemoizeFbtAndMacroOperandsInSameScope
import ReactCompiler.Choose.MergeReactiveScopesThatInvalidateTogether
import ReactCompiler.Choose.PropagateScopeDependenciesHIR
import ReactCompiler.Choose.PruneAlwaysInvalidatingScopes
import ReactCompiler.Choose.PruneNonEscapingScopes
import ReactCompiler.Choose.PruneNonReactiveDependencies
import ReactCompiler.Choose.PruneUnusedScopes
import ReactCompiler.Code.Known
import ReactCompiler.Flow.BuildReactiveFunction
import ReactCompiler.Flow.BuildReactiveScopeTerminalsHIR
import ReactCompiler.Flow.ConstantPropagation
import ReactCompiler.Flow.DeadCodeElimination
import ReactCompiler.Flow.ExtractScopeDeclarationsFromDestructuring
import ReactCompiler.Flow.FlattenScopes
import ReactCompiler.Flow.PropagateEarlyReturns
import ReactCompiler.Flow.PruneMaybeThrows
import ReactCompiler.Flow.PruneUnusedLValues
import ReactCompiler.Flow.PruneUnusedLabels
import ReactCompiler.Flow.PruneUnusedLabelsHIR
import ReactCompiler.Flow.RewriteInstructionKindsBasedOnReassignment
import ReactCompiler.Flow.Scopes
import ReactCompiler.Flow.StabilizeBlockIds
import ReactCompiler.Flow.Versions

/-!
# All passes, one after the other

In the order of React Compiler (`Pipeline.ts`): from the graphs of a function and of those within it to trees, in which the function has its blocks (`passes`), and then the blocks that it
remembers (`remember`). All versions of a function on its way are kept, so that `finished` can see that each one does the same as the one before. Nobody has to trust anything here.
-/

namespace ReactCompiler

namespace Code

open Choose

/-- A function and those within it, the outermost one first. -/
abbrev Graphs := Family Fn Op Ask

/-- What came out for a function and those within it. -/
structure Passed where
  /-- The versions of each function, after the graph that came in. -/
  versions : List (Fn × List (Version Op Ask))
  trees : List (Fn × Tree.Function Op Ask)
  /-- What each instruction is for the passes that choose the blocks. -/
  look : Action Op → Look
  types : Types
  /-- What each instruction is for the rules of React, in all versions. -/
  role : Action Op → Rules.Role

namespace Passes

structure State where
  graphs : Graphs
  versions : List (Fn × List (Version Op Ask)) := []

abbrev M := StateT State (Except String)

/-- All functions go through a pass. -/
def all (pass : String) (g : Graphs → Graphs) (drops : Bool := false) : M Unit := modify fun s =>
  let new := g s.graphs
  let next (n : Fn) (f : Graph.Function Op Ask) : Graph.Function Op Ask := (new.lookup n).getD f
  { graphs := s.graphs.map fun (n, f) => (n, next n f)
    versions := s.versions.map fun (n, vs) => match s.graphs.lookup n with
      | some f => if next n f = f then (n, vs) else (n, .graph pass drops (next n f) :: vs)
      | none => (n, vs) }

def each (g : Graph.Function Op Ask → Graph.Function Op Ask) (fs : Graphs) : Graphs := fs.map fun (n, f) => (n, g f)

def nested : Op → Option Fn
  | .function f _ | .objectMethod f _ => some f
  | _ => none

/-- A number that no variable has. -/
def next (fs : Graphs) : Nat := fs.foldl (fun n (_, f) => (f.returns :: f.places).foldl (fun n x => max n (max x.id x.decl + 1)) n) 0

/-- The types by the variables of the source. The operands of an instruction that runs are variables that are written once, so there is one type for each of them. -/
def declared (types : Types) (fs : Graphs) : Types := { types with of := fs.foldl (init := {}) fun of (_, f) => f.places.foldl (init := of) fun of x => match types.of[x.id]? with
  | some t => of.insert x.decl t
  | none => of }

end Passes

open Passes in
/-- `names` are those of the variables in the source. The passes that choose the blocks look at the outermost function only, since the others are made anew with it. -/
def passes (config : Config) (names : Nat → Option String) (fs : Graphs) : Except String Passed := do
  let named (d : Nat) : Bool := (names d).isSome
  let (main, _) :: _ := fs | throw "there is no function"
  let start : State := { graphs := fs, versions := fs.map fun (n, _) => (n, []) }
  let run : M Passed := do
    all "pruneMaybeThrows" (each (·.pruneMaybeThrows knows.calm))
    all "mergeConsecutiveBlocks" (each (·.mergeConsecutiveBlocks))
    all "enterSSA" (Family.enterSSA nested)
    all "eliminateRedundantPhi" (Family.eliminateRedundantPhi nested)
    all "constantPropagation" (Family.constantPropagation knows nested)
    -- what is known of the values
    let fs := (← get).graphs
    let some f := fs.lookup main | throw "there is no function"
    let sources := Sources.of (fs.map Prod.snd)
    let C : Context Op Ask := { look := sources.look, function := fun n => fs.lookup n, name := names, idle := knows.idle }
    let types ← inferTypes config C (next fs) f
    let (inners, n) ← analyseFunctions config C types f {} (next fs)
    let (doings, inners, _) ← inferMutationAliasingEffects config C types false n inners f
    all "deadCodeElimination" (each (·.deadCodeElimination knows.idle named)) true
    all "pruneMaybeThrows" (each (·.pruneMaybeThrows knows.calm))
    let some f := (← get).graphs.lookup main | throw "there is no function"
    let (f, ranges, _) ← inferMutationAliasingRanges C types inners false doings {} f
    let reactive := inferReactivePlaces C types inners ranges f
    let outermost (pass : String) (f : Graph.Function Op Ask) : M Unit := all pass fun fs => fs.map fun (n, g) => (n, if n = main then f else g)
    outermost "inferMutationAliasingRanges" f
    all "rewriteInstructionKindsBasedOnReassignment" (each fun f => match f.rewriteInstructionKindsBasedOnReassignment named with
      | .ok g => g
      | .error _ => f)
    let some f := (← get).graphs.lookup main | throw "there is no function"
    -- which instructions go together
    let s ← inferReactiveScopeVariables C types inners ranges 2 f
    let s := memoizeFbtAndMacroOperandsInSameScope config C inners ranges f s
    let s := s.alignMethodCallScopes (· matches .methodCall _) f
    let s ← s.alignObjectMethodScopes (· matches .objectMethod ..) (· matches .object _ | .extend _ | .jsx .. | .jsxFragment ..) f
    all "pruneUnusedLabelsHIR" (each (·.pruneUnusedLabelsHIR))
    let some f := (← get).graphs.lookup main | throw "there is no function"
    let s ← s.alignReactiveScopesToBlockScopesHIR f
    let s := s.mergeOverlappingReactiveScopesHIR (fun o x => (o matches .function .. | .objectMethod ..) && types.isPrimitive x) f
    let f ← f.buildReactiveScopeTerminalsHIR (s.list f)
    let s := s.renumbered f
    outermost "buildReactiveScopeTerminalsHIR" f
    let f := f.flattenReactiveLoopsHIR
    outermost "flattenReactiveLoopsHIR" f
    let f := f.flattenScopesWithHooksOrUseHIR fun i => (sources.look i).role types matches .hook | .lends
    outermost "flattenScopesWithHooksOrUseHIR" f
    let f := propagateScopeDependenciesHIR config C types inners s reactive f
    outermost "propagateScopeDependenciesHIR" f
    -- the trees
    let trees ← (← get).graphs.mapM fun (n, f) => return (n, ← f.buildReactiveFunction named)
    let made (pass : String) (trees : List (Fn × Tree.Function Op Ask)) : M Unit := modify fun s => { s with versions := s.versions.map fun (n, vs) => match trees.lookup n with
      | some t => (n, .tree pass t :: vs)
      | none => (n, vs) }
    made "buildReactiveFunction" trees
    let trees := trees.map fun (n, t) => (n, t.pruneUnusedLabels)
    made "pruneUnusedLabels" trees
    let trees := trees.map fun (n, t) => if n ≠ main then (n, t) else
      let t := pruneNonEscapingScopes config C types s t
      let t := pruneNonReactiveDependencies C types reactive t
      let t := pruneUnusedScopes t
      let t := mergeReactiveScopesThatInvalidateTogether C types t
      (n, pruneAlwaysInvalidatingScopes C t)
    made "pruneAlwaysInvalidatingScopes" (trees.filter (·.1 = main))
    let look (a : Action Op) : Look := sources.look { lvalue := default, action := a }
    let types' := declared types fs
    return { versions := (← get).versions.map fun (n, vs) => (n, vs.reverse), trees, look, types, role := fun a => (look (a.mapReads fun x => { x with id := x.decl })).role types' }
  return (← run.run start).1

/-! ## The blocks that are remembered -/

/-- The last passes, when the function remembers the blocks for which `keep` holds: all versions, the last one, and the guide for the check. What is within a scope that was given up belongs to
that one when `alsoGiven`, or it's for itself. -/
def withBlocks (named : Nat → Bool) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) (keep : Nat → Bool) (alsoGiven : Bool) : List (Version Op Ask) × Tree.Function Op Ask × Blocks.Guide :=
  let chosen := { t with body := dissolve alsoGiven false (giveUp (fun s => !keep s.id) t.body) }
  let early := chosen.propagateEarlyReturns { ask := .truth, yes := .primitive (.boolean true), no := .primitive (.boolean false) }
  let pruned := early.pruneUnusedLValues named
  let (taken, _) := pruned.extractScopeDeclarationsFromDestructuring (· matches .destructure _) pruned.nextVariable
  let stable := taken.stabilizeBlockIds
  let (done, guide) := Blocks.complete role stable
  ([.tree "the blocks" chosen, .tree "propagateEarlyReturns" early, .tree "pruneUnusedLValues" pruned, .tree "extractScopeDeclarationsFromDestructuring" taken, .tree "stabilizeBlockIds" stable,
    .tree "what the blocks depend on" done], done, guide)

/-- What comes out for a function that remembers some of its blocks. -/
structure Remembering where
  versions : List (Version Op Ask)
  tree : Tree.Function Op Ask
  guide : Blocks.Guide
  blocks : List Nat

/-- As many of its blocks as the check accepts, from the first one to the last one. -/
def remember (named : Nat → Bool) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) : Remembering :=
  let try_ (bs : List Nat) : Option Remembering := [true, false].findSome? fun alsoGiven =>
    let (versions, tree, guide) := withBlocks named role t bs.contains alsoGiven
    if Blocks.check role guide tree then some { versions, tree, guide, blocks := bs } else none
  let plain : Remembering := let (versions, tree, guide) := withBlocks named role t (fun _ => false) true; { versions, tree, guide, blocks := [] }
  ((Blocks.stmtsBlocks t.body).map (·.1.id)).foldl (fun r b => (try_ (b :: r.blocks)).getD r) plain

/-! ## The whole compiler, between the graphs and the trees -/

/-- A function that was compiled, with those within it: for each of them the graph that it was and the tree that it is now. When the outermost one has blocks, the check accepts them with
this guide. The others have none. -/
structure Compiled where
  main : Fn
  functions : List (Fn × Done knows)
  guide : Blocks.Guide
  accepted : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role guide p.2.tree = true

/-- What the passes made of `fs`, a function and those within it, and the blocks that it can remember, when all of that passes the checks. -/
def accept (fs : Graphs) (p : Passed) (main : Fn) (r : Remembering) : Except String Compiled := do
  let functions ← fs.mapM fun (f, g) => do
    let some vs := p.versions.lookup f | throw "there is no function"
    let vs := if f = main then vs ++ r.versions else vs
    let some d := finish knows p.role g vs | throw s!"{((Version.graph "" false g).refused knows p.role vs).getD ""} has changed what the function does"
    return (f, d)
  if h : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role r.guide p.2.tree = true then
    return { main, functions, guide := r.guide, accepted := h }
  else throw "its blocks don't pass the check"

/-- The outermost function is the first one of `fs`. When a function within it can't be compiled, it stays as it is in the source, too: the two are one text. -/
def compile (config : Config) (names : Nat → Option String) (fs : Graphs) : Except String Compiled := do
  let p ← passes config names fs
  let (main, _) :: _ := fs | throw "there is no function"
  let some t := p.trees.lookup main | throw "there is no function"
  accept fs p main (remember (fun d => (names d).isSome) p.role t)

end Code

end ReactCompiler
