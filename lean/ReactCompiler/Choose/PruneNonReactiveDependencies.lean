import ReactCompiler.Choose.InferReactivePlaces
import ReactCompiler.Choose.Trees

/-!
# pruneNonReactiveDependencies

A scope doesn't have to ask for values that are the same in every render (`PruneNonReactiveDependencies.ts`). But what comes out of a scope that was given up is made anew each time. And when a
scope depends on something, all that it makes can be another one next time.
-/

namespace ReactCompiler.Choose

open Std (TreeSet)
open Tree (Stmt Terminal Value)

namespace Reactive

variable {Op Ask : Type}

def add (x : Place) : StateM (TreeSet Nat) Unit := modify (·.insert x.id)

/-- What an instruction gives comes from what it reads. -/
def note (C : Context Op Ask) (types : Types) (i : Tree.Instr Op Ask) : StateM (TreeSet Nat) Unit := do
  let s ← get
  let to := i.lvalue.toList
  match C.lookAt i with
  | some (.load x) => if s.contains x.id then to.forM add
  | some (.store _ x y) => if s.contains y.id then (x :: to).forM add
  | some (.pattern _ _ parts x) => if s.contains x.id then ((parts.map Part.place).filter (!types.isStable ·) ++ to).forM add
  | some (.loadProperty x _) => if s.contains x.id then (to.filter (!types.isStable ·)).forM add
  | some (.loadElement x k) => if s.contains x.id || s.contains k.id then to.forM add
  | _ => pure ()

partial def block (C : Context Op Ask) (types : Types) (ss : List (Stmt Op Ask)) : StateM (TreeSet Nat) (List (Stmt Op Ask)) := ss.mapM fun
  | .instr i => do
    (instrs i.value ++ [i]).forM (note C types)
    return .instr i
  | .terminal t l n loc => return .terminal (← inside (fun v => (instrs v).forM (note C types)) (fun _ => pure ()) (block C types) t) l n loc
  | .prunedScope c body => return .prunedScope c (← block C types body)
  | .scope c body => do
    let body ← block C types body
    let s ← get
    let dependencies := c.dependencies.filter fun d => s.contains d.place.id
    if !dependencies.isEmpty then (c.declarations.map Prod.fst ++ c.reassignments).forM add
    return .scope { c with dependencies } body

/-- What the scopes that were given up make. -/
partial def remade (ss : List (Stmt Op Ask)) : List Place := ss.flatMap fun
  | .prunedScope c body => remade body ++ c.declarations.map Prod.fst
  | .scope _ body => remade body
  | .terminal t _ _ _ => ((inside (fun _ => pure ()) (fun _ => pure ()) (fun b => do
      modify (· ++ remade b)
      return b) t : StateM (List Place) _).run []).2
  | _ => []

end Reactive

open Reactive in
/-- `reactive` are the variables whose values can be others next time. -/
def pruneNonReactiveDependencies {Op Ask : Type} (C : Context Op Ask) (types : Types) (reactive : TreeSet Nat) (f : Tree.Function Op Ask) : Tree.Function Op Ask :=
  let reactive := (remade f.body).foldl (init := reactive) fun s x => if types.isPrimitive x || types.isRef x then s else s.insert x.id
  { f with body := ((block C types f.body).run reactive).1 }

end ReactCompiler.Choose
