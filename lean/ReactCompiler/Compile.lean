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

`Compiled.safe` is the theorem about what comes out.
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

end Passes

open Passes in
/-- `names` are those of the variables in the source. The passes that choose the blocks look at the outermost function only, since the others are made anew with it. -/
def passes (config : Config) (names : Nat → Option String) (fs : Graphs) : Except Refusal Passed := do
  let named (d : Nat) : Bool := (names d).isSome
  let (main, _) :: _ := fs | throw (Refusal.broken "there is no function")
  let start : State := { graphs := fs, versions := fs.map fun (n, _) => (n, []) }
  let run : M Passed := do
    all "pruneMaybeThrows" (each (·.pruneMaybeThrows knows.calm))
    all "mergeConsecutiveBlocks" (each (·.mergeConsecutiveBlocks))
    all "enterSSA" (Family.enterSSA nested)
    all "eliminateRedundantPhi" (Family.eliminateRedundantPhi nested)
    all "constantPropagation" (Family.constantPropagation knows nested)
    -- what is known of the values
    let fs := (← get).graphs
    let f ← found (fs.lookup main)
    let sources := Sources.of (fs.map Prod.snd)
    let C : Context Op Ask := { look := sources.look, function := fun n => fs.lookup n, name := names, idle := knows.idle }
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
    all "deadCodeElimination" (each (·.deadCodeElimination knows.idle named)) true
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
      let trees := trees.map fun (n, t) => if n ≠ main then (n, t) else
        let t := pruneNonEscapingScopes config C types s t
        let t := pruneNonReactiveDependencies C types reactive t
        let t := pruneUnusedScopes t
        let t := mergeReactiveScopesThatInvalidateTogether C types t
        (n, pruneAlwaysInvalidatingScopes C t)
      made "pruneAlwaysInvalidatingScopes" (trees.filter (·.1 = main))
      let look (a : Action Op) : Look := sources.look { lvalue := default, action := a }
      let sure := declared sure fs
      return { versions := (← get).versions.map fun (n, vs) => (n, vs.reverse), trees, look, types, role := fun a => roleOf sure look (a.mapReads fun x => { x with id := x.decl }), mistakes, advice }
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

/-- As many of its blocks as the check accepts, from the first one to the last one. `fits` says whether a tree can be written as text. -/
def remember (named : Nat → Bool) (look : Action Op → Look) (role : Action Op → Rules.Role) (t : Tree.Function Op Ask) (fits : Tree.Function Op Ask → Bool := fun _ => true) :
    Remembering :=
  let try_ (bs : List Nat) : Option Remembering := [true, false].findSome? fun alsoGiven =>
    let (versions, tree, guide) := withBlocks named look role t bs.contains alsoGiven
    if fits tree && Blocks.check role guide tree then some { versions, tree, guide, blocks := bs } else none
  ((Blocks.stmtsBlocks t.body).map (·.1.id)).foldl (fun r b => (try_ (b :: r.blocks)).getD r) (forget named look role t)

/-! ## The whole compiler, between the graphs and the trees -/

/-- A function that was compiled, with those within it: for each of them the graph that it was and the tree that it is now. When the outermost one has blocks, the check accepts them with
this guide. The others have none. -/
structure Compiled where
  main : Fn
  functions : List (Fn × Done knows)
  guide : Blocks.Guide Op Ask
  accepted : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role guide p.2.tree = true

/-- What the passes made of `fs`, a function and those within it, and the blocks that it can remember, when nothing is wrong with the function and all of that passes the checks. -/
def accept (fs : Graphs) (p : Passed) (main : Fn) (r : Remembering) : Except Refusal Compiled := do
  unless p.mistakes.isEmpty do throw p.mistakes
  let functions ← fs.mapM fun (f, g) => do
    let some vs := p.versions.lookup f | throw (Refusal.broken "there is no function")
    let vs := if f = main then vs ++ r.versions else vs
    let some d := finish knows p.role g vs | throw (Refusal.broken s!"{((Version.graph "" false g).refused knows p.role vs).getD ""} has changed what the function does")
    return (f, d)
  if h : ∀ p ∈ functions, Blocks.stmtsBlocks p.2.tree.body = [] ∨ p.1 = main ∧ Blocks.check p.2.role r.guide p.2.tree = true then
    return { main, functions, guide := r.guide, accepted := h }
  else throw (Refusal.broken "its blocks don't pass the check")

/-- The outermost function is the first one of `fs`. When a function within it can't be compiled, it stays as it is in the source, too: the two are one text. -/
def compile (config : Config) (names : Nat → Option String) (fs : Graphs) : Except Refusal Compiled := do
  let p ← passes config names fs
  let (main, _) :: _ := fs | throw (Refusal.broken "there is no function")
  let some t := p.trees.lookup main | throw (Refusal.broken "there is no function")
  accept fs p main (remember (fun d => (names d).isSome) p.look p.role t)

/-! ## What comes out is safe -/

namespace Compiled

/-- The functions of a program of which each was compiled. -/
def all (cs : List Compiled) : List (Fn × Done knows) := cs.flatMap (·.functions)

/-- The program of the graphs, which is what the functions are in the source. -/
def source (cs : List Compiled) : Fn → Graph.Function Op Ask := Done.before (all cs)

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

theorem lookup_all (f : Fn) : ∀ cs : List Compiled, (all cs).lookup f = (owner cs f).bind fun c => c.functions.lookup f
  | [] => rfl
  | c :: cs => by
    simp only [all, owner, List.flatMap_cons, List.lookup_append, List.find?_cons]
    cases h : c.functions.lookup f with
    | some d => simp [h]
    | none => simpa [all, owner] using lookup_all f cs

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
    | none => simp only [hl, Option.bind_some, hd] at h; simp [Blocks.stmtsBlocks] at h
    | some d =>
      simp only [hl, Option.bind_some, hd] at h ⊢
      rcases c.accepted _ (mem_of_lookup hd) with hn | ⟨_, hc⟩
      · simp [hn] at h
      · exact hc

section
variable (S : Setting) (cs : List Compiled)

instance : DecidableEq S.meaning.Fn := inferInstanceAs (DecidableEq Fn)
instance : DecidableEq S.meaning.Op := inferInstanceAs (DecidableEq Op)
instance : DecidableEq S.meaning.Ask := inferInstanceAs (DecidableEq Ask)

/-- spec 002 FR1: whatever the passes have done, the program of the trees does what the program of the graphs does. Nothing is remembered here. -/
theorem correct : Correct S.memory S.likeness (F := Graph.form S.meaning) (G := Tree.form S.meaning) (source cs) (result cs) :=
  have h := Done.correct (N := S.known) S.known_right (all cs)
  ⟨h.same.of_equal S.likeness_lawful S.ended_self, fun g => (h.covers g).of_equal S.likeness_lawful S.ended_self⟩

/-- spec 001 FR2, spec 002 FR2: a program of which each function was compiled is safe when it remembers its blocks. `g` uses its functions. With `g`, the program of the graphs has to keep the
Rules of React in the functions that remember something, and it has to do nothing of which the facts about the machine have no proof. `roles` says what its instructions are for these rules.
React takes worlds for the same that nobody can tell apart. -/
theorem safe {R : Rules.React S.meaning} {g : S.meaning.Going}
    (kept : Rules.Kept (F := Graph.form S.meaning) (mem := S.memory) (source cs) (fun f => Graph.At.role (roles cs f)) S.footing (remembers cs) R g)
    (never : Rules.NeverStops (F := Graph.form S.meaning) (mem := S.memory) (source cs) (⟨.instr g, []⟩, .none S.memory))
    (near : ∀ {m n u u' w w'}, S.likeness.world m u u' → S.likeness.world n w w' → (R.near u w ↔ R.near u' w')) (whole : S.footing.whole g) :
    Safe S.memory S.likeness g (F := Graph.form S.meaning) (source cs) (Blocks.remembering R (result cs) Eq) := by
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
  exact (Blocks.check_safe S.footing_lawful kept (fun f => remembers_checked) (fun f => remembers_not) S.likeness_lawful S.sweeps near whole).before S.likeness_lawful
    ((correct S cs).covers g)

end

end Compiled

end Code

end ReactCompiler
