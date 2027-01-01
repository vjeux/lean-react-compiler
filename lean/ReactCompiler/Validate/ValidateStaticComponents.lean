import ReactCompiler.Choose.Types
import Std.Data.TreeMap

/-!
# validateStaticComponents

A component that is made in a render is another one in the next render, and loses its state (`ValidateStaticComponents.ts`). This is advice.
-/

namespace ReactCompiler.Validate

open Std (TreeMap)
open Choose

def validateStaticComponents {Op Ask : Type} (C : Context Op Ask) (f : Graph.Function Op Ask) : List Complaint :=
  let returns (g : Graph.Function Op Ask) : Bool := g.blocks.any fun b => b.last matches .return .explicit _ | .return .implicit _
  -- where the values were made that are others in the next render, and the functions among them
  let (_, _, out) := f.blocks.foldl (init := (({} : TreeMap Nat Loc), ({} : TreeMap Nat Nat), ([] : List Complaint))) fun (made, functions, out) b =>
    let made := b.phis.foldl (init := made) fun made φ => match φ.operands.findSome? fun (_, x) => made[x.id]? with
      | some l => made.insert φ.place.id l
      | none => made
    b.instrs.foldl (init := (made, functions, out)) fun (made, functions, out) i =>
      let x := i.lvalue.id
      match C.look i with
      | .load y => ((made[y.id]?.map (made.insert x ·)).getD made, functions, out)
      | .store _ z y => ((made[y.id]?.map fun l => (made.insert x l).insert z.id l).getD made, functions, out)
      | .function g => (made.insert x i.loc, functions.insert x g, out)
      | .call g _ =>
        -- a function that returns nothing gives no component
        let isNothing := ((functions[g.id]?).bind C.function).any fun g => !g.async && !g.generator && !returns g
        (if isNothing then made else made.insert x i.loc, functions, out)
      | .new .. | .callMethod .. => (made.insert x i.loc, functions, out)
      | .jsx (some tag) .. => (made, functions, out ++ (made[tag.id]?).toList.map fun l => {
          category := .staticComponents
          reason := "Cannot create components during render"
          description := some "Components created during render will reset their state each time they are created. Declare components outside of render"
          notes := [(some tag.loc, "This component is created during render"), (some l, "The component is created during render here")] })
      | _ => (made, functions, out)
  out

end ReactCompiler.Validate
