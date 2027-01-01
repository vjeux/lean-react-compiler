import ReactCompiler.Choose.Look
import ReactCompiler.Choose.Trees

/-!
# What a block loads at its beginning is loaded before it

React Compiler compares `props.a` when a block needs no more of `props`, and the props are another object in every render. Here the block begins after its first loads: they run in every render, and
the block depends on what they gave. The function does the same in the same order, so the check of `Flow` has nothing against it. A load that comes after something else stays in the block. So
does a method that the block calls, since there is no text for reading it before the block: `o.m(a)` is one expression.
-/

namespace ReactCompiler.Choose

open Tree

variable {Op Ask : Type} (look : Action Op → Look)

/-- It only loads something, or keeps what was loaded. -/
partial def isLoad : Value Op Ask → Bool
  | .action a => match look a with
    | .load _ | .store .. | .primitive .. | .loadGlobal _ | .loadProperty .. | .loadElement .. => true
    | _ => false
  | .optional _ _ o rest => isLoad o.value && isLoad rest
  | _ => false

/-- It loads something from an object. -/
def isPath : Value Op Ask → Bool
  | .action a => match look a with
    | .loadProperty .. | .loadElement .. => true
    | _ => false
  | .optional .. => true
  | _ => false

/-- The values that are called as methods within a value. -/
partial def methodsOf : Value Op Ask → List Nat
  | .action a => match look a with
    | .callMethod _ f _ => [f.decl]
    | _ => []
  | .logical _ l r => methodsOf l ++ methodsOf r
  | .conditional _ t y n => methodsOf t ++ methodsOf y ++ methodsOf n
  | .sequence is v => is.flatMap (methodsOf ·.value) ++ methodsOf v
  | .optional _ _ o rest => methodsOf o.value ++ methodsOf rest

/-- The same within statements. -/
partial def methodsIn (ss : List (Stmt Op Ask)) : List Nat := ss.flatMap fun
  | .instr i => methodsOf look i.value
  | .scope _ body | .prunedScope _ body => methodsIn body
  | .terminal t _ _ _ =>
    let visit : StateM (List Nat) (Terminal Op Ask) := inside (fun v => modify (methodsOf look v ++ ·)) (fun _ => pure ()) (fun b => do modify (methodsIn b ++ ·); return b) t
    (visit.run []).2

/-- The first statements of a block that load something, up to the last one that loads from an object, and the others. -/
def firstLoads (body : List (Stmt Op Ask)) : List (Stmt Op Ask) × List (Stmt Op Ask) :=
  let methods := methodsIn look body
  let loads := body.takeWhile fun | .instr i => isLoad look i.value && !i.lvalue.any (methods.contains ·.decl) | _ => false
  let n := loads.length - (loads.reverse.takeWhile fun | .instr i => !isPath look i.value | _ => true).length
  (body.take n, body.drop n)

partial def loadBefore (ss : List (Stmt Op Ask)) : List (Stmt Op Ask) := ss.flatMap fun
  | .scope s body =>
    let (loads, rest) := firstLoads look (loadBefore body)
    loads ++ if rest.isEmpty then [] else [.scope s rest]
  | .prunedScope s body => [.prunedScope s (loadBefore body)]
  | .terminal t l n loc => [.terminal (Id.run (inside (fun _ => pure ()) (fun _ => pure ()) (fun b => pure (loadBefore b)) t)) l n loc]
  | s => [s]

end ReactCompiler.Choose
