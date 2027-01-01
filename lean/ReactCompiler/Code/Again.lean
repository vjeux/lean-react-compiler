import ReactCompiler.Code.Codegen
import ReactCompiler.Code.Entry
import ReactCompiler.Code.Known

/-!
# What comes out is read again

Nobody has to trust `codegen`. `lower` makes the text that it wrote a graph again, and the check of `Flow` compares this graph with the tree that the text was written from
(`Flow/Apart.lean`). So both ends of the compiler rest on one claim, that a graph from `lower` does what its text does (spec 002 FR3). Here is what the two have to have in common before they
can be compared.
-/

namespace ReactCompiler.Code

open Std (HashMap)

/-- The instructions of a tree, in the order of the text. -/
def actionsOf (t : Tree.Function Op Ask) : List (Action Op) := (t.body.foldl (init := []) (Codegen.eachStmt (fun as _ v => match v with
  | .action a => a :: as
  | _ => as) fun as _ => as)).reverse

/-- The function that an instruction makes. -/
def Op.nested? : Op → Option Fn
  | .function f _ | .objectMethod f _ => some f
  | _ => none

/-- A function and those within it, in the order in which the text has them. `fuel` says how deep they can be. -/
def functionsIn (fs : List (Fn × Tree.Function Op Ask)) : Nat → Fn → List Fn
  | 0, _ => []
  | fuel + 1, f => f :: match fs.lookup f with
    | none => []
    | some t => (actionsOf t).flatMap fun
      | .op o .. => o.nested?.elim [] (functionsIn fs fuel)
      | _ => []

/-- With other numbers for the functions. -/
def renumber (map : HashMap Fn Fn) (g : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let op : Op → Op
    | .function h s => .function (map.getD h h) s
    | .objectMethod h s => .objectMethod (map.getD h h) s
    | o => o
  { g with blocks := g.blocks.map fun b => { b with instrs := b.instrs.map fun i => { i with action := match i.action with
    | .op o args kind targets => .op (op o) args kind targets
    | a => a } } }

/-- The instructions of the text beside those of the trees. The text leaves out what does nothing, like `-0;`. -/
def beside : List (Action Op) → List (Action Op) → List (Action Op × Action Op)
  | _, [] | [], _ => []
  | a :: new, b :: old => if (match a, b with | .op o .., .op o' .. => o == o' | _, _ => false) then (a, b) :: beside new old else beside (a :: new) old

/-- Without what React has got (`Place.given`). -/
def plain (a : Action Op) : Action Op := a.mapReads fun x => { x with given := false }

/-- The instructions of the text that do something, each with the one of the trees. They are in the same order. -/
def bothOf (old new : List (Tree.Function Op Ask)) : List (Action Op × Action Op) :=
  let doings (ts : List (Tree.Function Op Ask)) : List (Action Op) := ts.flatMap fun t => ((actionsOf t).filter fun | .op o .. => !o.isIdle | _ => false).map plain
  beside (doings new) (doings old)

/-- What the instructions of the text are for the rules of React. `both` is from `bothOf`. The variables of the text have numbers from `free` on, and no other ones have such a number. -/
def rolesAgain (role : Action Op → Rules.Role) (free : Nat) (both : List (Action Op × Action Op)) (a : Action Op) : Rules.Role :=
  let other (a : Action Op) : Rules.Role := match a with
    | .op o .. => if o.isIdle then .computes else .calls
    | _ => .reads
  let a := plain a
  if (Codegen.argsOf a ++ Codegen.targetsOf a).any (free ≤ ·.decl) then ((both.find? (·.1 == a)).map fun (_, b) => role b).getD (other a) else role a

end ReactCompiler.Code
