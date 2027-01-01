import ReactCompiler.Validate.Analysis

/-!
# validateLocalsNotReassignedAfterRender

A function that writes a variable of the component does that for the render in which it was made, and a later render has another variable. So such a function may be called while the component
renders, and not later: it's no handler of an event and nothing for an effect (`ValidateLocalsNotReassignedAfterRender.ts`).
-/

namespace ReactCompiler.Validate

open Std (TreeMap TreeSet)
open Choose

structure Reassigned where
  /-- The variables of the component that functions within it have, too. -/
  shared : TreeSet Nat := {}
  found : Array Complaint := #[]

/-- Where a function writes a variable of the component. -/
structure Written where
  place : Place
  /-- The function itself doesn't, but one that it gives. -/
  isGiven : Bool := false

/-- The place where a function writes a variable of the component that comes to somebody who can call it later. For a function within the component it's the one that it writes when it's called.
`isLate` says that it runs after the render in any case, as what is in an async function does. -/
partial def reassignment {Op Ask : Type} (A : Analysis Op Ask) (isInner isLate : Bool) (f : Graph.Function Op Ask) (doings : Doings) : StateM Reassigned (Option Written) := do
  let share (x : Place) : StateM Reassigned Unit := modify fun s => { s with shared := s.shared.insert x.id }
  -- what the functions write, by the variables that have them
  let mut writes : TreeMap Nat Place := {}
  -- the functions that only write something themselves
  let mut direct : TreeSet Nat := {}
  for b in f.blocks do
    for i in b.instrs do
      match A.look i with
      | .function g | .objectMethod g =>
        let some g := A.inners[g]? | continue
        let isLate := isLate || g.graph.async
        let own ← reassignment A true isLate g.graph g.doings
        if own.any (!·.isGiven) then direct := direct.insert i.lvalue.id
        if let some x := own.map Written.place <|> (A.reads i).findSome? (writes[·.id]?) then
          if isLate then
            let said : Complaint := {
              category := .immutability
              reason := "Cannot reassign variable in async function"
              description := some "Reassigning a variable in an async function can cause inconsistent behavior on subsequent renders. Consider using state instead"
              notes := [(some x.loc, s!"Cannot reassign {A.called x "variable"}")] }
            modify fun s => { s with found := s.found.push said }
            return none
          writes := writes.insert i.lvalue.id x
      | .store _ x y => if let some z := writes[y.id]? then writes := (writes.insert x.id z).insert i.lvalue.id z
      | .load x => if let some z := writes[x.id]? then writes := writes.insert i.lvalue.id z
      | .declareContext _ x => if !isInner then share x
      | .storeContext _ x y =>
        if isInner && (← get).shared.contains x.id then return some { place := x }
        if !isInner then share x
        if let some z := writes[y.id]? then writes := (writes.insert x.id z).insert i.lvalue.id z
      | .updateContext x =>
        if isInner && (← get).shared.contains x.id then return some { place := x }
        if !isInner then share x
      | look =>
        -- some functions are known to keep nothing of what they get
        let keepsNothing (g : Place) : Bool := (A.types.signature? (A.types.get g)).any Call.noAlias
        let used := match look with
          -- called where it's written: React Compiler has the body there in place of the call (`InlineImmediatelyInvokedFunctionExpressions.ts`)
          | .call g [] => if direct.contains g.id then [] else if keepsNothing g then [g] else A.uses doings i
          | .call g _ => if keepsNothing g then [g] else A.uses doings i
          | .callMethod x g _ => if keepsNothing g then [x, g] else A.uses doings i
          | _ => A.uses doings i
        for x in used do
          if let some z := writes[x.id]? then
            if x.effect = .freeze then return some { place := z }
            for y in A.writes i do writes := writes.insert y.id z
    for x in b.last.variables do if let some z := writes[x.id]? then return some { place := z, isGiven := true }
  return none

def validateLocalsNotReassignedAfterRender {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) (doings : Doings) : List Complaint :=
  let (written, s) := (reassignment A false false f doings).run {}
  s.found.toList ++ match written with
    | some { place := x, .. } =>
      let name := A.called x "variable"
      [{ category := .immutability
         reason := "Cannot reassign variable after render completes"
         description := some s!"Reassigning {name} after render has completed can cause inconsistent behavior on subsequent renders. Consider using state instead"
         notes := [(some x.loc, s!"Cannot reassign {name} after render completes")] }]
    | none => []

end ReactCompiler.Validate
