import ReactCompiler.Choose.Trees
import Std.Data.TreeSet

/-!
# pruneAlwaysInvalidatingScopes

Gives up scopes that depend on an object which is made anew in each render (`PruneAlwaysInvalidatingScopes.ts`): they would run each time.
-/

namespace ReactCompiler.Choose

open Std (TreeSet)
open Tree (Stmt Terminal Value)

namespace Invalid

structure State where
  /-- Another object whenever it's made. -/
  fresh : TreeSet Nat := {}
  /-- And it isn't remembered. -/
  lost : TreeSet Nat := {}

variable {Op Ask : Type}

def note (C : Context Op Ask) (isInside : Bool) (i : Tree.Instr Op Ask) (s : State) : State :=
  let copies (x : Place) (to : List Place) : State :=
    let add (m : TreeSet Nat) := if m.contains x.id then to.foldl (fun m y => m.insert y.id) m else m
    { fresh := add s.fresh, lost := add s.lost }
  match C.lookAt i with
  | some (.array _) | some (.object ..) | some (.jsx ..) | some (.jsxFragment ..) | some (.new ..) => i.lvalue.toList.foldl (init := s) fun s x =>
    { fresh := s.fresh.insert x.id, lost := if isInside then s.lost else s.lost.insert x.id }
  | some (.store _ x y) => copies y [x]
  | some (.load x) => copies x i.lvalue.toList
  | _ => s

partial def block (C : Context Op Ask) (isInside : Bool) (ss : List (Stmt Op Ask)) : StateM State (List (Stmt Op Ask)) := ss.mapM fun
  | .instr i => do
    modify (note C isInside i)
    return .instr i
  | .terminal t l n loc => return .terminal (← inside (fun _ => pure ()) (fun _ => pure ()) (block C isInside) t) l n loc
  | .prunedScope c body => return .prunedScope c (← block C isInside body)
  | .scope c body => do
    let body ← block C true body
    let s ← get
    if c.dependencies.any fun d => s.lost.contains d.place.id then
      modify fun s => { s with lost := (c.declarations.map Prod.fst ++ c.reassignments).foldl (fun m x => if s.fresh.contains x.id then m.insert x.id else m) s.lost }
      return .prunedScope c body
    return .scope c body

end Invalid

def pruneAlwaysInvalidatingScopes {Op Ask : Type} (C : Context Op Ask) (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := ((Invalid.block C false f.body).run {}).1 }

end ReactCompiler.Choose
