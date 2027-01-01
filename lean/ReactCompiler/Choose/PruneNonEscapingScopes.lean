import ReactCompiler.Choose.InferMutationAliasingEffects
import ReactCompiler.Choose.Trees

/-!
# pruneNonEscapingScopes

Gives up scopes whose values nobody else gets to see (`PruneNonEscapingScopes.ts`). Others see what the function returns and what it gives to a hook, and all that these are made of. What only
serves to make something within the function is as good when it's made anew.

There is one exception. When a scope is remembered, all that it depends on has to be remembered as well, since it would run again each time otherwise.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)
open Tree (Stmt Terminal Value)

namespace Escape

/-- When a value has to be remembered. -/
inductive Level where
  /-- Two such values can be compared, so it never has to be. -/
  | never
  /-- Only when a scope that is remembered depends on it. -/
  | forced
  /-- When one of those is that it comes from, too. -/
  | conditional
  /-- When somebody else sees it. -/
  | memoized
deriving DecidableEq

def Level.rank : Level → Nat
  | .never => 0 | .forced => 1 | .conditional => 2 | .memoized => 3

def Level.join (a b : Level) : Level := if a.rank < b.rank then b else a

/-- What is known of a variable of the source. -/
structure Node where
  level : Level := .never
  /-- Where its values come from. -/
  sources : List Nat := []
  /-- The scopes that make them. -/
  scopes : List Nat := []

structure State where
  /-- The variable that a temporary was loaded from. -/
  loaded : TreeMap Nat Nat := {}
  nodes : TreeMap Nat Node := {}
  /-- What others see, the last one first. -/
  seen : List Nat := []

structure Env (Op Ask : Type) where
  config : Config
  context : Context Op Ask
  types : Types
  scopes : Scopes

abbrev M := StateM State

variable {Op Ask : Type}

def add (xs : List Nat) (x : Nat) : List Nat := if xs.contains x then xs else xs ++ [x]

def source (x : Place) : M Nat := return (← get).loaded.getD x.decl x.decl

/-- The scope that makes a value at the instruction `n` makes the variable, too. -/
def note (E : Env Op Ask) (n : Nat) (x : Place) (v : Nat) : M Unit := do
  let some c := E.scopes.at? n x.id | return
  modify fun s => { s with nodes := s.nodes.modify v fun m => { m with scopes := add m.scopes c } }

/-- The variables that get a value from an instruction, and those that it comes from. -/
def plain (E : Env Op Ask) (n : Nat) (a : Action Op) (to : Option Place) : List (Place × Level) × List Place :=
  let to (l : Level) : List (Place × Level) := (to.map (·, l)).toList
  let all := a.reads
  let changed := (all.filter fun x => x.effect matches .capture | .store | .mutateMaybe | .mutateIteratorMaybe | .mutate | .unknown).map (·, Level.memoized)
  let calls (callee : Place) := if ((E.types.signature? (E.types.get callee)).map Call.noAlias).getD false then (to .memoized, []) else (to .memoized ++ changed, all)
  match E.context.look { id := n, lvalue := default, action := a } with
  | .jsx .. | .jsxFragment .. => (to .memoized, all)
  | .advance it x y => ((y, .conditional) :: to .conditional, it :: x.toList)
  | .getProperties x => (to .conditional, [x])
  | .close .. => (to .never, [])
  | .loadForUpdate x _ y => ((y, .conditional) :: to .conditional, [x])
  | .nextPropertyOf _ | .startMemoize .. | .finishMemoize .. | .debugger | .deleteElement .. | .deleteProperty .. | .loadGlobal _ | .metaProperty | .template _ | .primitive .. | .jsxText | .binary .. | .unary .. =>
    if E.config.preserveManualMemoization then (to .conditional, all) else (to .never, [])
  | .await x | .typeCast x | .getIterator x | .load x | .loadContext x | .loadProperty x _ | .loadElement x _ => (to .conditional, [x])
  | .iteratorNext it x => (to .conditional, [it, x])
  | .declareContext _ x => ((x, .memoized) :: to .forced, [])
  | .declare _ x => ((x, .forced) :: to .forced, [])
  | .update x y => ((x, .conditional) :: to .conditional, [y])
  | .updateContext x => ((x, .conditional) :: to .conditional, [x])
  | .store _ x y | .storeElement x _ y => ((x, .conditional) :: to .conditional, [y])
  | .storeContext _ x y => ((x, .memoized) :: to .conditional, [y])
  | .storeGlobal _ x => (to .forced, [x])
  | .pattern _ _ parts x => (to .conditional ++ parts.map fun
      | .one _ y => (y, Level.conditional)
      | .rest y => (y, .memoized), [x])
  | .taggedTemplate f | .call f _ | .callMethod _ f _ => calls f
  | .regExp | .objectMethod _ | .function _ | .array _ | .new .. | .object .. | .extend .. | .storeProperty .. => (changed ++ to .memoized, all)
  | .unsupported => (to .never, [])

mutual

/-- The same for any value (`computeMemoizationInputs`). The instructions within it are looked at on the way. -/
partial def inputs (E : Env Op Ask) (n : Nat) (to : Option Place) : Value Op Ask → M (List (Place × Level) × List Place)
  | .action a => return plain E n a to
  | .conditional _ _ y z | .logical _ y z => do
    let (_, xs) ← inputs E n none y
    let (_, ys) ← inputs E n none z
    return ((to.map (·, Level.conditional)).toList, xs ++ ys)
  | .sequence is v => do
    for i in is do visit E i
    return ((to.map (·, Level.conditional)).toList, (← inputs E n none v).2)
  | .optional _ _ i v => do
    visit E i
    return ((to.map (·, Level.conditional)).toList, (← inputs E n none v).2)

/-- `visitValueForMemoization` -/
partial def visit (E : Env Op Ask) (i : Tree.Instr Op Ask) : M Unit := do
  let (to, sources) ← inputs E i.id i.lvalue i.value
  let sources ← sources.mapM fun x => return (x, ← source x)
  for (x, v) in sources do note E i.id x v
  for (x, level) in to do
    let v ← source x
    modify fun s =>
      let m := s.nodes.getD v {}
      { s with nodes := s.nodes.insert v { m with level := m.level.join level, sources := sources.foldl (fun xs (_, w) => if w = v then xs else add xs w) m.sources } }
    note E i.id x v
  match E.context.lookAt i, i.lvalue with
  | some (.load x), some y => modify fun s => { s with loaded := s.loaded.insert y.decl x.decl }
  | some (.call f args), _ | some (.callMethod _ f args), _ =>
    -- a hook can keep what it gets
    if (E.types.hook? f).isSome && !((E.types.signature? (E.types.get f)).map Call.noAlias).getD false then
      modify fun s => { s with seen := ((args.filterMap Arg.place?).map (·.decl)).reverse ++ s.seen }
  | _, _ => pure ()

end

/-- The instructions in a part of a loop. -/
partial def value (E : Env Op Ask) : Value Op Ask → M Unit
  | .action _ => pure ()
  | .logical _ l r => do value E l; value E r
  | .conditional _ t y n => do value E t; value E y; value E n
  | .sequence is v => do is.forM (visit E); value E v
  | .optional _ _ i v => do visit E i; value E v

partial def block (E : Env Op Ask) (around : List Nat) (ss : List (Stmt Op Ask)) : M (List (Stmt Op Ask)) := ss.mapM fun s => do
  let within (cs : List Nat) (x : Nat) : M Unit := modify fun s => { s with nodes := s.nodes.modify x fun m => { m with scopes := cs.foldl add m.scopes } }
  match s with
  | .instr i => visit E i
  | .scope c body =>
    for x in c.reassignments do within (around ++ [c.id]) x.decl
    discard (block E (around ++ [c.id]) body)
  | .prunedScope _ body => discard (block E around body)
  | .terminal t _ _ _ =>
    discard (inside (value E) (fun _ => pure ()) (block E around) t)
    if let .return x := t then
      modify fun s => { s with seen := x.decl :: s.seen }
      within around x.decl
  return s

/-- What has been looked at, and what has to be remembered. -/
structure Marks where
  known : TreeMap Nat Bool := {}
  scopes : TreeSet Nat := {}

/-- Whether a variable has to be remembered (`computeMemoizedIdentifiers`). `needs` says what a scope depends on. -/
partial def mark (s : State) (needs : TreeMap Nat (List Nat)) (x : Nat) (force : Bool) : StateM Marks Bool := do
  if let some b := (← get).known[x]? then return b
  let some m := s.nodes[x]? | return false
  modify fun t => { t with known := t.known.insert x false }
  let mut any := false
  for y in m.sources do if ← mark s needs y false then any := true
  let is := match m.level with
    | .memoized => true
    | .conditional => any || force
    | .forced => force
    | .never => false
  if is then
    modify fun t => { t with known := t.known.insert x true }
    for c in m.scopes do
      if (← get).scopes.contains c then continue
      modify fun t => { t with scopes := t.scopes.insert c }
      for y in needs.getD c [] do discard (mark s needs y true)
  return is

end Escape

open Escape in
/-- Scopes have the numbers of the instructions in the tree. -/
def pruneNonEscapingScopes {Op Ask : Type} (config : Config) (C : Context Op Ask) (types : Types) (scopes : Scopes) (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  let E : Env Op Ask := { config, context := C, types, scopes }
  let start : State := { nodes := .ofList (f.params.map fun p => (p.place.decl, ({ level := .never } : Node))) }
  let (_, s) := (block E [] f.body).run start
  let needs : TreeMap Nat (List Nat) := .ofList ((scopesIn f.body).map fun c => (c.id, c.dependencies.map (·.place.decl)))
  let (_, t) := (s.seen.reverse.forM fun x => discard (mark s needs x false) : StateM Marks Unit).run {}
  let isSeen (x : Place) : Bool := t.known.getD x.decl false
  -- one without any output can have an early return in it
  { f with body := giveUp (fun c => !((c.declarations.isEmpty && c.reassignments.isEmpty) || c.earlyReturn.isSome || c.declarations.any (fun (x, _) => isSeen x) || c.reassignments.any isSeen)) f.body }

end ReactCompiler.Choose
