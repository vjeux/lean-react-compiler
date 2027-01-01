import ReactCompiler.Choose.InferTypes
import ReactCompiler.Choose.Trees

/-!
# mergeReactiveScopesThatInvalidateTogether

Makes one scope of two when both run again at the same time anyway (`MergeReactiveScopesThatInvalidateTogether.ts`): when they depend on the same, or when the second one depends on what the
first one makes. That saves places in the cache, and questions.

What is between the two goes into the scope as well, so it has to be something that can be left out, and nobody else may need it. A scope within another one that depends on the same is no
scope of its own.
-/

namespace ReactCompiler.Choose

open Std (TreeMap)
open Tree (Stmt Terminal Value)

namespace Merge

variable {Op Ask : Type}

def samePath (a b : List PathStep) : Bool := a.map (fun p => (p.property, p.optional)) = b.map fun p => (p.property, p.optional)

def same (a b : List Dependency) : Bool := a.length = b.length && a.all fun d => b.any fun e => d.place.decl = e.place.decl && samePath d.path e.path

/-! ## Where a variable is read last -/

abbrev Last := TreeMap Nat Nat

def read (n : Nat) (x : Place) : StateM Last Unit := modify fun m => m.insert x.decl (max n (m.getD x.decl 0))

mutual

/-- `n` is the number of the instruction. -/
partial def lastInValue (n : Nat) : Value Op Ask → StateM Last Unit
  | .action a => a.reads.forM (read n)
  | .logical _ l r => do lastInValue n l; lastInValue n r
  | .conditional _ t y z => do lastInValue n t; lastInValue n y; lastInValue n z
  | .sequence is v => do
    is.forM lastInInstr
    lastInValue (is.foldl (fun n i => max n i.id) n) v
  | .optional _ _ i v => do
    lastInInstr i
    lastInValue (max n i.id) v

partial def lastInInstr (i : Tree.Instr Op Ask) : StateM Last Unit := lastInValue i.id i.value

end

partial def last (ss : List (Stmt Op Ask)) : StateM Last (List (Stmt Op Ask)) := ss.mapM fun s => do
  match s with
  | .instr i => lastInInstr i
  | .scope _ body | .prunedScope _ body => discard (last body)
  | .terminal t _ n _ => discard (inside (lastInValue n) (read n) last t)
  return s

/-! ## Merging -/

/-- A scope into which the next one can go. -/
structure Open (Op Ask : Type) where
  scope : Scope Ask
  body : Array (Stmt Op Ask)
  /-- What comes after it, and the variables that this writes. -/
  after : Array (Stmt Op Ask) := #[]
  written : List Nat := []

/-- It's another one whenever the scope runs again. -/
def isFresh (types : Types) (x : Place) : Bool := match types.get x with
  | .object (some s) => ["BuiltInArray", "BuiltInObject", "BuiltInFunction", "BuiltInJsx"].contains s
  | .function .. => true
  | _ => false

def canGrow (types : Types) (c : Scope Ask) : Bool := c.dependencies.isEmpty || c.declarations.any fun (x, _) => isFresh types x

/-- `loaded` says which variable a temporary was loaded from. -/
def canMerge (types : Types) (loaded : TreeMap Nat Nat) (a b : Scope Ask) : Bool :=
  a.reassignments.isEmpty && b.reassignments.isEmpty && (same a.dependencies b.dependencies || same (a.declarations.map fun (x, _) => { place := x }) b.dependencies ||
    (!b.dependencies.isEmpty && b.dependencies.all fun d => d.path.isEmpty && isFresh types d.place && a.declarations.any fun (x, _) => x.decl = d.place.decl || some x.decl = loaded[d.place.decl]?))

structure State (Op Ask : Type) where
  out : Array (Stmt Op Ask) := #[]
  current : Option (Open Op Ask) := none

def State.close (s : State Op Ask) : State Op Ask := match s.current with
  | some c => { out := s.out.push (.scope c.scope c.body.toList) ++ c.after }
  | none => s

def State.push (s : State Op Ask) (i : Stmt Op Ask) : State Op Ask := match s.current with
  | some c => { s with current := some { c with after := c.after.push i } }
  | none => { s with out := s.out.push i }

def State.write (s : State Op Ask) (xs : List Place) : State Op Ask := { s with current := s.current.map fun c => { c with written := c.written ++ xs.map (·.decl) } }

/-- One after the other. -/
def step (C : Context Op Ask) (types : Types) (last : Last) (s : State Op Ask) (stmt : Stmt Op Ask) : StateM (TreeMap Nat Nat) (State Op Ask) := do
  match stmt with
  | .instr i =>
    let to := i.lvalue.toList
    match C.lookAt i, s.current with
    | _, none => return s.push stmt
    | some (.load x), _ =>
      to.forM fun y => modify (·.insert y.decl x.decl)
      return (s.write to).push stmt
    | some (.binary ..), _ | some (.loadElement ..), _ | some .jsxText, _ | some (.loadGlobal _), _ | some (.primitive ..), _ | some (.loadProperty ..), _ | some (.template _), _ | some (.unary ..), _ =>
      return (s.write to).push stmt
    | some (.store .const x y), _ =>
      modify fun m => m.insert x.decl (m.getD y.decl y.decl)
      return (s.write (x :: to)).push stmt
    | _, _ => return s.close.push stmt
  | .scope c body =>
    let start (s : State Op Ask) : State Op Ask := if canGrow types c then { s with current := some { scope := c, body := body.toArray } } else s.push stmt
    match s.current with
    | none => return start s
    | some o =>
      if canMerge types (← get) o.scope c && o.written.all fun x => last.getD x 0 < c.stop then
        let stop := max o.scope.stop c.stop
        let new := c.declarations.filter fun (x, _) => !o.scope.declarations.any (·.1.id = x.id)
        -- what nobody needs after both is no output any more
        let declarations := (o.scope.declarations ++ new).filter fun (x, _) => stop ≤ last.getD x.decl 0
        let both : Open Op Ask := { scope := { o.scope with stop, declarations, merged := o.scope.merged ++ [c.id] }, body := o.body ++ o.after ++ body.toArray }
        let s := { s with current := some both }
        return if canGrow types c then s else s.close
      else return start s.close
  | _ => return s.close.push stmt

/-- `around` is what the scope around it depends on. -/
partial def block (C : Context Op Ask) (types : Types) (last : Last) (around : Option (List Dependency)) (ss : List (Stmt Op Ask)) : StateM (TreeMap Nat Nat) (List (Stmt Op Ask)) := do
  let ss ← ss.mapM fun s => do
    match s with
    | .scope c body =>
      let body ← block C types last (some c.dependencies) body
      return if around.any (same · c.dependencies) then body else [.scope c body]
    | .prunedScope c body => return [.prunedScope c (← block C types last around body)]
    | .terminal t l n loc => return [.terminal (← inside (fun _ => pure ()) (fun _ => pure ()) (block C types last around) t) l n loc]
    | s => return [s]
  return (← ss.flatten.foldlM (step C types last) {}).close.out.toList

end Merge

open Merge in
def mergeReactiveScopesThatInvalidateTogether {Op Ask : Type} (C : Context Op Ask) (types : Types) (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  let last := ((last f.body).run {}).2
  { f with body := ((block C types last none f.body).run {}).1 }

end ReactCompiler.Choose
