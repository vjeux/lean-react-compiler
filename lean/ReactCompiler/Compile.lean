import ReactCompiler.Blocks.Checked
import ReactCompiler.Blocks.Propose
import ReactCompiler.Choose.AnalyseFunctions
import ReactCompiler.Choose.InferReactivePlaces
import ReactCompiler.Choose.JavaScript
import ReactCompiler.Choose.LoadBefore
import ReactCompiler.Choose.MemoizeFbtAndMacroOperandsInSameScope
import ReactCompiler.Choose.MergeReactiveScopesThatInvalidateTogether
import ReactCompiler.Choose.PropagateScopeDependenciesHIR
import ReactCompiler.Choose.PruneAlwaysInvalidatingScopes
import ReactCompiler.Choose.PruneNonEscapingScopes
import ReactCompiler.Choose.PruneNonReactiveDependencies
import ReactCompiler.Choose.PruneUnusedScopes
import ReactCompiler.Code.Forget
import ReactCompiler.Code.Rules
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
import ReactCompiler.Validate.Mistakes

/-!
# All passes, one after the other

In the order of React Compiler (`Pipeline.ts`): from the graphs of a function and of those within it to trees, in which the function has its blocks (`passes`), and then the blocks that it
remembers (`remember`). All versions of a function on its way are kept. `accept` sees that each one does the same as the one before, and that the check of the blocks accepts the last one.
Nobody has to trust anything that comes before that.

The calls of `useMemo` and `useCallback` are left out at the start, as if React had forgotten what it had for them (`Code/Forget.lean`), as far as the blocks remember the same (`chosen`).

`Compiled.safe` is the theorem about what comes out.
-/

namespace ReactCompiler

namespace Code

open Choose

/-- A function and those within it, the outermost one first. -/
abbrev Graphs := Family Fn Op Ask

/-- What came out for a function and those within it. -/
structure Passed where
  /-- The calls of `useMemo` and `useCallback` that were left out of the outermost function. -/
  dropped : Std.TreeSet Nat := {}
  /-- Those of them that need no block: the function calls nothing unknown, and what it gives is no object, or nobody gets to see it. So nobody can tell how often it runs. -/
  free : Std.TreeSet Nat := {}
  /-- The variables with a ref, or with what sets a state. They are the same in every render. -/
  stable : Std.TreeSet Nat := {}
  /-- The versions of each function, after the graph that came in. -/
  versions : List (Fn × List (Version Op Ask))
  trees : List (Fn × Tree.Function Op Ask)
  /-- What each instruction is for the passes that choose the blocks. -/
  look : Action Op → Look
  types : Types
  /-- What each instruction is for the rules of React, in all versions. -/
  role : Action Op → Rules.Role
  /-- What is wrong with the function. Then it stays as it is in the source. -/
  mistakes : List Complaint := []
  advice : List Complaint := []

namespace Passes

structure State where
  graphs : Graphs
  versions : List (Fn × List (Version Op Ask)) := []

abbrev M := StateT State (Except Refusal)

/-- What has to be there. -/
def found {α : Type} : Option α → M α
  | some a => return a
  | none => throw (Refusal.broken "there is no function")

/-- What the passes may know of the marks for `useMemo`: that they stay. -/
def keepsMarks : Knows Op Ask :=
  let isMark (o : Op) : Bool := o matches .startMemoize _ | .finishMemoize _
  { knows with gives := fun o cs => if isMark o then none else knows.gives o cs, idle := fun o => !isMark o && knows.idle o }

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

/-- The types by the variables of the source. One that is written more than once has a type when all its values have the same one. -/
def declared (types : Types) (fs : Graphs) : Types :=
  let ids : Std.TreeMap Nat (List Nat) := fs.foldl (init := {}) fun m (_, f) => f.places.foldl (init := m) fun m x =>
    let old := m.getD x.decl []
    if old.contains x.id then m else m.insert x.decl (x.id :: old)
  { types with of := ids.foldl (init := {}) fun of d is => match is.map (types.of[·]?) with
    | some t :: ts => if ts.all fun u => u.any (InferTypes.same t) then of.insert d t else of
    | _ => of }

/-- The functions that call something of which nothing is known, or that gives another value each time, and those that make such a function. Somebody can tell how often one of them runs:
`() => "id-" + nextId()`. -/
def unsure (look : Graph.Instr Op → Look) (types : Types) (fs : Graphs) : Std.TreeSet Nat :=
  let isUnsure (found : Std.TreeSet Nat) (i : Graph.Instr Op) : Bool := match look i with
    | .call f args | .callMethod _ f args | .new f args => match types.signature? (types.get f) with
      | some c => c.impure && (!c.impureIfNoArgs || args.isEmpty)
      | none => true
    | .taggedTemplate _ | .await _ | .storeGlobal .. | .unsupported => true
    | .function g | .objectMethod g => found.contains g
    | _ => false
  fs.foldl (init := {}) fun found _ => fs.foldl (init := found) fun found (n, f) => if f.blocks.any fun b => b.instrs.any (isUnsure found) then found.insert n else found

end Passes

/-- The functions when React has forgotten what it had for these calls of the outermost one. -/
def forgotten (main : Fn) (dropped : Std.TreeSet Nat) (fs : Graphs) : Graphs := fs.map fun (n, f) => (n, if n = main then f.forget (Forget.what f dropped) else f)

open Passes in
/-- `names` are those of the variables in the source. The passes that choose the blocks look at the outermost function only, since the others are made anew with it. `dropped` are the calls of
`useMemo` and `useCallback` that are left out of it. -/
def passes (config : Config) (names : Nat → Option String) (fs : Graphs) (dropped : Std.TreeSet Nat := {}) : Except Refusal Passed := do
  let named (d : Nat) : Bool := (names d).isSome
  let (main, source) :: _ := fs | throw (Refusal.broken "there is no function")
  let fs := forgotten main dropped fs
  let start : State := { graphs := fs, versions := fs.map fun (n, _) => (n, []) }
  let run : M Passed := do
    unless dropped.isEmpty do all "the marks for useMemo" fun fs => fs.map fun (n, f) => (n, if n = main then Forget.marked dropped (next fs) f else f)
    all "pruneMaybeThrows" (each (·.pruneMaybeThrows knows.calm))
    all "mergeConsecutiveBlocks" (each (·.mergeConsecutiveBlocks))
    all "enterSSA" (Family.enterSSA nested)
    all "eliminateRedundantPhi" (Family.eliminateRedundantPhi nested)
    all "constantPropagation" (Family.constantPropagation keepsMarks nested)
    -- what is known of the values
    let fs := (← get).graphs
    let f ← found (fs.lookup main)
    let sources := Sources.of (fs.map Prod.snd)
    let C : Context Op Ask := { look := sources.look, function := fun n => fs.lookup n, name := names, idle := keepsMarks.idle }
    let types ← inferTypes config C (next fs) f
    let sure := types.certain
    let analyse (config : Config) : Except Refusal (Doings × Inners Op Ask) := do
      let (inners, n) ← analyseFunctions config C types f {} (next fs)
      let (doings, inners, _) ← inferMutationAliasingEffects config C types false n inners f
      return (doings, inners)
    let (doings, inners) ← analyse config
    -- what is a mistake is what the original takes for one
    let (said, saidInners) ← analyse { config with hiddenCode := false }
    let early := Validate.early config C types f
    all "deadCodeElimination" (each (·.deadCodeElimination keepsMarks.idle named (sources.copies.values.map (·.id)))) true
    all "pruneMaybeThrows" (each (·.pruneMaybeThrows knows.calm))
    let now ← found ((← get).graphs.lookup main)
    let { graph := f, ranges, .. } := inferMutationAliasingRanges C types inners false doings {} now
    let reactive := inferReactivePlaces C types inners ranges f
    let { graph := g, ranges := saidRanges, complaints, .. } := inferMutationAliasingRanges C types saidInners false said {} now
    let A : Validate.Analysis Op Ask := { config, context := C, types, inners := saidInners }
    -- an element and the object that is made for it can have the same mistake
    let mistakes := (early ++ complaints ++ (← Validate.late A g said) ++ Validate.last A (inferReactivePlaces C types saidInners saidRanges g).contains g).eraseDups
    let advice := Validate.advice config C f
    let outermost (pass : String) (f : Graph.Function Op Ask) : M Unit := all pass fun fs => fs.map fun (n, g) => (n, if n = main then f else g)
    let blocks : M Passed := do
      outermost "inferMutationAliasingRanges" f
      all "rewriteInstructionKindsBasedOnReassignment" (each fun f => match f.rewriteInstructionKindsBasedOnReassignment named with
        | .ok g => g
        | .error _ => f)
      let f ← found ((← get).graphs.lookup main)
      -- a block can have the value of `useMemo` also when it's no object
      let calls := (Forget.calls source named).filter fun c => dropped.contains c.id
      let unsure := unsure sources.look sure fs
      let values : Std.TreeSet Nat := .ofList ((calls.filter fun c => c.runs.any unsure.contains).map (·.id))
      let known := types
      let types := { types with of := f.blocks.foldl (fun of b => b.instrs.foldl (fun of i => if values.contains i.lvalue.decl then of.insert i.lvalue.id .poly else of) of) types.of }
      -- which instructions go together
      let s ← inferReactiveScopeVariables C types inners ranges 2 f
      let s := memoizeFbtAndMacroOperandsInSameScope config C inners ranges f s
      let s := s.alignMethodCallScopes (· matches .methodCall _) f
      let s ← s.alignObjectMethodScopes (· matches .objectMethod ..) (· matches .object _ | .extend _ | .jsx .. | .jsxFragment ..) f
      all "pruneUnusedLabelsHIR" (each (·.pruneUnusedLabelsHIR))
      let f ← found ((← get).graphs.lookup main)
      let s ← s.alignReactiveScopesToBlockScopesHIR f
      let s := s.mergeOverlappingReactiveScopesHIR (fun o x => (o matches .function .. | .objectMethod ..) && types.isPrimitive x) f
      let f ← f.buildReactiveScopeTerminalsHIR (s.list f)
      let s := s.renumbered f
      outermost "buildReactiveScopeTerminalsHIR" f
      let f := f.flattenReactiveLoopsHIR
      outermost "flattenReactiveLoopsHIR" f
      let f := f.flattenScopesWithHooksOrUseHIR fun i => (sources.look i).role sure matches .hook | .lends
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
      let inBlocks (t : Tree.Function Op Ask) : Std.TreeSet Nat := (Blocks.stmtsBlocks t.body).foldl (fun s (_, body) => s.insertMany (Blocks.stmtsWrites body)) {}
      let unseen := ((trees.lookup main).map fun t => (inBlocks (pruneNonEscapingScopes config C types s t)).foldl (·.erase ·) (inBlocks t)).getD {}
      let trees := trees.map fun (n, t) => if n ≠ main then (n, t) else
        let t := pruneNonEscapingScopes config C types s t
        let t := pruneNonReactiveDependencies C types reactive t
        let t := pruneUnusedScopes t
        let t := { t with body := Forget.unmarked t.body }
        let t := mergeReactiveScopesThatInvalidateTogether C types t
        (n, pruneAlwaysInvalidatingScopes C t)
      made "pruneAlwaysInvalidatingScopes" (trees.filter (·.1 = main))
      let look (a : Action Op) : Look := sources.look { lvalue := default, action := a }
      let sure := declared sure fs
      let other (a : Action Op) : Rules.Role := roleOf sure look (a.mapReads fun x => { x with id := x.decl })
      let all (p : Place → Bool) : Std.TreeSet Nat := fs.foldl (fun s (_, f) => f.places.foldl (fun s x => if p x then s.insert x.decl else s) s) {}
      let stable := all known.isStable
      let noObject := all known.isPrimitive
      let free := .ofList ((calls.filter fun c => !c.runs.any unsure.contains && (stable.contains c.value || noObject.contains c.value || unseen.contains c.value)).map (·.id))
      return { dropped, free, stable, versions := (← get).versions.map fun (n, vs) => (n, vs.reverse), trees, look, types, role := Forget.role (Forget.went source dropped) other, mistakes, advice }
    tryCatch blocks fun why => throw (mistakes ++ why)
  return (← run.run start).1

/-! ## The blocks that are remembered -/

/-- The last passes, when the function remembers the blocks for which `keep` holds: all versions, the last one, and the guide for the check. What is within a scope that was given up belongs to
that one when `alsoGiven`, or it's for itself. -/
def withBlocks (named : Nat → Bool) (look : Action Op → Look) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) (keep : Nat → Bool) (alsoGiven : Bool) :
    List (Version Op Ask) × Tree.Function Op Ask × Blocks.Guide Op Ask :=
  let chosen := { t with body := dissolve alsoGiven false (giveUp (fun s => !keep s.id) t.body) }
  let before := { chosen with body := loadBefore look chosen.body }
  let early := before.propagateEarlyReturns { ask := .truth, yes := .primitive (.boolean true), no := .primitive (.boolean false) }
  let pruned := early.pruneUnusedLValues named
  let (taken, _) := pruned.extractScopeDeclarationsFromDestructuring (· matches .destructure _) pruned.nextVariable
  let stable := taken.stabilizeBlockIds
  let (done, guide) := Blocks.complete role stable
  ([.tree "the blocks" chosen, .tree "loads before the blocks" before, .tree "propagateEarlyReturns" early, .tree "pruneUnusedLValues" pruned, .tree "extractScopeDeclarationsFromDestructuring" taken, .tree "stabilizeBlockIds" stable,
    .tree "what the blocks depend on" done], done, guide)

/-- What comes out for a function that remembers some of its blocks. -/
structure Remembering where
  versions : List (Version Op Ask)
  tree : Tree.Function Op Ask
  guide : Blocks.Guide Op Ask
  blocks : List Nat

/-- None of its blocks. -/
def forget (named : Nat → Bool) (look : Action Op → Look) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) : Remembering :=
  let (versions, tree, guide) := withBlocks named look role t (fun _ => false) true
  { versions, tree, guide, blocks := [] }

/-- As many of its blocks as the check accepts, from the first one to the last one. `fits` says whether a tree can be written as text, and `allowed` which blocks may be remembered at all. -/
def remember (named : Nat → Bool) (look : Action Op → Look) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) (fits : Tree.Function Op Ask → Bool := fun _ => true)
    (allowed : Nat → Bool := fun _ => true) : Remembering :=
  let try_ (bs : List Nat) : Option Remembering := [true, false].findSome? fun alsoGiven =>
    let (versions, tree, guide) := withBlocks named look role t bs.contains alsoGiven
    if fits tree && Blocks.check role guide tree then some { versions, tree, guide, blocks := bs } else none
  (((Blocks.stmtsBlocks t.body).map (·.1.id)).filter allowed).foldl (fun r b => (try_ (b :: r.blocks)).getD r) (forget named look role t)

/-! ## The calls of `useMemo` and `useCallback` -/

/-- Whether the value of a call that was left out is remembered as long as its array says, or nobody can tell the difference. -/
def isKept (g : Graph.Function Op Ask) (p : Passed) (r : Remembering) (c : Forget.Call) : Bool :=
  p.free.contains c.id || c.isKept g p.stable.contains ((Blocks.stmtsBlocks r.tree.body).map fun (s, body) => (s, Blocks.stmtsWrites body))

/-- All passes, and the blocks that `remember` finds then. The calls of `useMemo` and `useCallback` are left out as far as the blocks remember what these remembered. Who wrote such a call wants the
value to stay the same one, so the others stay. -/
def chosen (config : Config) (names : Nat → Option String) (fs : Graphs) (remember : Passed → Remembering) : Except Refusal (Passed × Remembering) := do
  let (_, g) :: _ := fs | throw (Refusal.broken "there is no function")
  let all := if config.dropManualMemoization then Forget.calls g fun x => (names x).isSome else []
  let rec go : Nat → List Forget.Call → Except Refusal (Passed × Remembering)
    | 0, _ | _, [] => do let p ← passes config names fs; return (p, remember p)
    | n + 1, cs => do match passes config names fs (.ofList (cs.map (·.id))) with
      | .error why => if why.isMistake then throw why else go 0 []
      | .ok p =>
        let r := remember p
        if !p.mistakes.isEmpty then return (p, r)
        let kept := cs.filter (isKept g p r)
        if kept.length == cs.length then return (p, r) else go n kept
  go 4 all

/-! ## The whole compiler, between the graphs and the trees -/

/-- A function that went through all passes, and what it was before: `graph` is `source` without the calls in `dropped`, as if React had forgotten what it had for them. -/
structure Piece extends Done knows where
  source : Graph.Function Op Ask
  dropped : Std.TreeSet Nat := {}
  forgets : graph = source.forget (Forget.what source dropped)

/-- A function that was compiled, with those within it: for each of them the graph that it was and the tree that it is now. When the outermost one has blocks, the check accepts them with
this guide. The others have none. -/
structure Compiled where
  main : Fn
  functions : List (Fn × Piece)
  guide : Blocks.Guide Op Ask
  accepted : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role guide p.2.tree = true

/-- What the passes made of `fs`, a function and those within it, and the blocks that it can remember, when nothing is wrong with the function and all of that passes the checks. -/
def accept (fs : Graphs) (p : Passed) (main : Fn) (r : Remembering) : Except Refusal Compiled := do
  unless p.mistakes.isEmpty do throw p.mistakes
  let functions ← fs.mapM fun (f, g) => do
    let some vs := p.versions.lookup f | throw (Refusal.broken "there is no function")
    let vs := if f = main then vs ++ r.versions else vs
    let dropped := if f = main then p.dropped else {}
    let now := g.forget (Forget.what g dropped)
    match h : finish knows p.role now vs with
    | some d => return (f, { d with source := g, dropped, forgets := finish_graph h })
    | none => throw (Refusal.broken s!"{((Version.graph "" false now).refused knows p.role vs).getD ""} has changed what the function does")
  if h : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role r.guide p.2.tree = true then
    return { main, functions, guide := r.guide, accepted := h }
  else throw (Refusal.broken "its blocks don't pass the check")

/-- The outermost function is the first one of `fs`. When a function within it can't be compiled, it stays as it is in the source, too: the two are one text. -/
def compile (config : Config) (names : Nat → Option String) (fs : Graphs) : Except Refusal Compiled := do
  let (main, _) :: _ := fs | throw (Refusal.broken "there is no function")
  let (p, r) ← chosen config names fs fun p => remember (fun d => (names d).isSome) p.look p.role ((p.trees.lookup main).getD { body := [] })
  accept fs p main r

/-! ## What comes out is safe -/

namespace Compiled

/-- The functions of a program of which each was compiled. -/
def pieces (cs : List Compiled) : List (Fn × Piece) := cs.flatMap (·.functions)

def all (cs : List Compiled) : List (Fn × Done knows) := (pieces cs).map fun (f, d) => (f, d.toDone)

/-- The program of the graphs, which is what the functions are in the source. -/
def source (cs : List Compiled) (f : Fn) : Graph.Function Op Ask := match (pieces cs).lookup f with
  | some d => d.source
  | none => { entry := 0, blocks := [] }

/-- What React may forget: what it has for the calls of `useMemo` and `useCallback` that were left out. -/
def what (cs : List Compiled) (f : Fn) : Graph.Instr Op → Option (Forgotten Op) := match (pieces cs).lookup f with
  | some d => Forget.what d.source d.dropped
  | none => fun _ => none

/-- The same program when it has forgotten that. -/
def forgotten (cs : List Compiled) : Fn → Graph.Function Op Ask := Done.before (all cs)

/-- The program of the trees. -/
def result (cs : List Compiled) : Fn → Tree.Function Op Ask := Done.after (all cs)

/-- What the instructions are for the rules of React, in both of them. -/
def roles (cs : List Compiled) : Fn → Action Op → Rules.Role := Done.roles (all cs)

/-- The functions of the program that remember something. -/
def remembers (cs : List Compiled) (f : Fn) : Bool := !(Blocks.stmtsBlocks (result cs f).body).isEmpty

/-- The one that a function came with. -/
def owner (cs : List Compiled) (f : Fn) : Option Compiled := cs.find? fun c => (c.functions.lookup f).isSome

/-- With these guides the check accepts all blocks of the program. -/
def guides (cs : List Compiled) (f : Fn) : Blocks.Guide Op Ask := match owner cs f with
  | some c => c.guide
  | none => { has := fun _ => [], holds := fun _ => [], home := fun _ => none }

theorem lookup_pieces (f : Fn) : ∀ cs : List Compiled, (pieces cs).lookup f = (owner cs f).bind fun c => c.functions.lookup f
  | [] => rfl
  | c :: cs => by
    simp only [pieces, owner, List.flatMap_cons, List.lookup_append, List.find?_cons]
    cases h : c.functions.lookup f with
    | some d => simp [h]
    | none => simpa [pieces, owner] using lookup_pieces f cs

theorem lookup_done (f : Fn) : ∀ ps : List (Fn × Piece), (ps.map fun (f, d) => (f, d.toDone)).lookup f = (ps.lookup f).map (·.toDone)
  | [] => rfl
  | (g, d) :: ps => by
    simp only [List.map_cons, List.lookup_cons]
    cases f == g with
    | true => rfl
    | false => exact lookup_done f ps

theorem lookup_all (f : Fn) (cs : List Compiled) : (all cs).lookup f = ((owner cs f).bind fun c => c.functions.lookup f).map (·.toDone) := by
  rw [all, lookup_done, lookup_pieces]

theorem forgotten_eq (cs : List Compiled) (f : Fn) : forgotten cs f = (source cs f).forget (what cs f) := by
  simp only [forgotten, Done.before, all, lookup_done, source, what]
  cases (pieces cs).lookup f with
  | none => exact (Graph.Function.forget_none _).symm
  | some d => exact d.forgets

theorem mem_of_lookup {α β : Type} [DecidableEq α] {x : α} {y : β} : ∀ {ps : List (α × β)}, ps.lookup x = some y → (x, y) ∈ ps
  | [], h => by cases h
  | (z, w) :: ps, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hz; cases h; rw [eq_of_beq hz]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem remembers_not {cs : List Compiled} {f : Fn} (h : ¬remembers cs f = true) : Blocks.stmtsBlocks (result cs f).body = [] := by simpa [remembers] using h

theorem remembers_checked {cs : List Compiled} {f : Fn} (h : remembers cs f = true) : Blocks.check (roles cs f) (guides cs f) (result cs f) = true := by
  have hl := lookup_all f cs
  unfold remembers result Done.after at h
  unfold roles guides result Done.roles Done.after
  cases ho : owner cs f with
  | none => rw [hl, ho] at h; simp [Blocks.stmtsBlocks] at h
  | some c =>
    rw [ho] at hl
    cases hd : c.functions.lookup f with
    | none => simp only [hl, Option.bind_some, hd, Option.map_none] at h; simp [Blocks.stmtsBlocks] at h
    | some d =>
      simp only [hl, Option.bind_some, hd, Option.map_some] at h ⊢
      rcases c.accepted _ (mem_of_lookup hd) with hn | ⟨_, hc⟩
      · simp [hn] at h
      · exact hc

section
variable (S : Setting) (cs : List Compiled)

instance : DecidableEq S.meaning.Fn := inferInstanceAs (DecidableEq Fn)
instance : DecidableEq S.meaning.Op := inferInstanceAs (DecidableEq Op)
instance : DecidableEq S.meaning.Ask := inferInstanceAs (DecidableEq Ask)

/-- spec 001 FR2: the runs of the source in which objects may be reused and React may forget. Each instruction of `what` is forgotten by itself here, which is more than React does: a run can
leave out the read of `useMemo` and call it all the same. `safe` is about the one program in which all of them are forgotten together. -/
noncomputable abbrev runs : Runs S.meaning := Graph.forgetting (M := S.meaning) (what cs) S.memory (source cs)

/-- spec 002 FR1: a program that calls a function where it called `useMemo` with it does only what the source can do when React forgets. -/
theorem forgets (g : S.meaning.Going) : Covers S.likeness g (runs S cs) (reusing S.memory (F := Graph.form S.meaning) (forgotten cs)) := by
  have fair (f : Fn) : Graph.Fair (what cs f) := by
    unfold what
    cases (pieces cs).lookup f with
    | none => exact fun _ _ h => nomatch h
    | some d => exact Forget.fair _ _
  have h := Graph.Forget.covers (M := S.meaning) (mem := S.memory) (what := what cs) fair (source cs) g
  rw [show Graph.Forget.program (M := S.meaning) (what cs) (source cs) = forgotten cs from funext fun f => (forgotten_eq cs f).symm] at h
  exact h.of_equal S.likeness_lawful S.ended_self

omit S in
/-- Where no call was left out it's the source itself. -/
theorem forgotten_same (h : ∀ c ∈ cs, ∀ p ∈ c.functions, p.2.dropped.isEmpty = true) : forgotten cs = source cs := by
  funext f
  have : what cs f = fun _ => none := by
    unfold what
    cases hl : (pieces cs).lookup f with
    | none => rfl
    | some d =>
      obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 (mem_of_lookup hl)
      simp only [Forget.what, h c hc _ hd, ite_true]
  rw [forgotten_eq, this, Graph.Function.forget_none]

/-- spec 002 FR1: whatever the passes have done, the program of the trees does what the program of the graphs does when React has forgotten. Nothing is remembered here. -/
theorem correct : Correct S.memory S.likeness (F := Graph.form S.meaning) (G := Tree.form S.meaning) (forgotten cs) (result cs) :=
  have h := Done.correct (N := S.known) S.known_right (all cs)
  ⟨h.same.of_equal S.likeness_lawful S.ended_self, fun g => (h.covers g).of_equal S.likeness_lawful S.ended_self⟩

/-- spec 001 FR2, spec 002 FR2: a program of which each function was compiled is safe when it remembers its blocks: it does what the program of the graphs can do with `f()` in the place of the
calls `useMemo(f, deps)` that were left out (`forgotten`). Where none was, that is the source itself (`forgotten_same`). `g` uses its functions. With `g`, this same program has to keep the Rules of
React in the functions that remember something, and it has to do nothing of which the facts about the machine have no proof. `roles` says what its instructions are for these rules. React takes
worlds for the same that nobody can tell apart. -/
theorem safe {R : Rules.React S.meaning} {g : S.meaning.Going}
    (kept : Rules.Kept (F := Graph.form S.meaning) (mem := S.memory) (forgotten cs) (fun f => Graph.At.role (roles cs f)) S.footing (remembers cs) R g)
    (never : Rules.NeverStops (F := Graph.form S.meaning) (mem := S.memory) (forgotten cs) (⟨.instr g, []⟩, .none S.memory))
    (near : ∀ {m n u u' w w'}, S.likeness.world m u u' → S.likeness.world n w w' → (R.near u w ↔ R.near u' w')) (whole : S.footing.whole g) :
    Safe S.memory S.likeness g (F := Graph.form S.meaning) (forgotten cs) (Blocks.remembering R (result cs) Eq) := by
  have known := S.known_lawful (Likeness.equal_lawful S.meaning) (.equal S.starts) fun _ _ => rfl
  have quick := S.known_quick (A := S.footing) S.gives_sees
  obtain ⟨_, kept⟩ := Done.through (N := S.known)
    (Φ := fun {F} P r => Rules.NeverStops (F := F) (mem := S.memory) P (⟨.instr g, []⟩, .none S.memory) ∧ Rules.Kept (mem := S.memory) P r S.footing (remembers cs) R g)
    (fun _ h hP =>
      let sims := fun f => Classical.choice ((h f).keeps known quick)
      ⟨Rules.NeverStops.pass sims S.footing_lawful hP.1, Rules.Kept.pass sims S.footing_lawful hP.1 hP.2⟩) (all cs) ⟨never, kept⟩
  have same : (fun f => Tree.At.role (M := S.meaning) (Done.roles (all cs) f)) = Blocks.roleAt (M := S.meaning) (roles cs) := by
    funext f p
    cases p with
    | inside now _ _ => cases now with
      | value v => cases v <;> rfl
      | _ => rfl
    | _ => rfl
  replace kept := (congrArg (fun r => Rules.Kept (F := Tree.form S.meaning) (mem := S.memory) (result cs) r S.footing (remembers cs) R g) same).mp kept
  exact (Blocks.check_safe S.footing_lawful kept (fun f => remembers_checked) (fun f => remembers_not) S.likeness_lawful S.sweeps near whole).before S.likeness_lawful ((correct S cs).covers g)

/-- What is safe so is among the runs of the source in which React may forget. -/
theorem safe_source {g : S.meaning.Going} {out : Runs S.meaning} (h : Safe S.memory S.likeness g (F := Graph.form S.meaning) (forgotten cs) out) : Covers S.likeness g (runs S cs) out :=
  (forgets S cs g).trans S.likeness_lawful h.1

end

end Compiled

end Code

end ReactCompiler
