import ReactCompiler.Validate.Analysis

/-!
# validateNoFreezingKnownMutableFunctions

A hook or a component that gets a function can call it at any time. So a function that changes a local variable whenever it's called isn't for them
(`ValidateNoFreezingKnownMutableFunctions.ts`).
-/

namespace ReactCompiler.Validate

open Std (TreeMap)
open Choose

def validateNoFreezingKnownMutableFunctions {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) (doings : Doings) : List Complaint := Id.run do
  -- what a call of a function changes for sure
  let mut changed : TreeMap Nat Place := {}
  let mut out := #[]
  let given (changed : TreeMap Nat Place) (x : Place) : List Complaint := match x.effect, changed[x.id]? with
    | .freeze, some y =>
      let name := A.called y "a local variable"
      [{ category := .immutability
         reason := "Cannot modify local variables after render completes"
         description := some s!"This argument is a function which may reassign or mutate {name} after render, which can cause inconsistent behavior on subsequent renders. Consider using state instead"
         notes := [(some x.loc, s!"This function may (indirectly) reassign or modify {name} after render"), (some y.loc, s!"This modifies {name}")] }]
    | _, _ => []
  for b in f.blocks do
    for i in b.instrs do
      match A.look i with
      | .load x => if let some y := changed[x.id]? then changed := changed.insert i.lvalue.id y
      | .store _ x y => if let some z := changed[y.id]? then changed := (changed.insert i.lvalue.id z).insert x.id z
      | .function g =>
        let some g := A.inners[g]? | continue
        for e in g.effects do
          let .mutate _ conditionally x _ := e | continue
          if let some y := changed[x.id]? then changed := changed.insert i.lvalue.id y
          else if !conditionally && g.context.any (·.id = x.id) && !A.types.isRef x then
            changed := changed.insert i.lvalue.id x
            break
      | _ => for x in A.uses doings i do out := out ++ given changed x
    for x in b.last.variables do out := out ++ given changed x
  return out.toList

end ReactCompiler.Validate
