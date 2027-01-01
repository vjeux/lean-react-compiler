import ReactCompiler.Flow.Dominators
import ReactCompiler.Validate.Analysis

/-!
# validateNoSetStateInRender

A component that sets a state in each render is rendered again after each render (`ValidateNoSetStateInRender.ts`). That counts for a call of a function that does so, too.
-/

namespace ReactCompiler.Validate

open Std (TreeSet)
open Choose

def inMemo (loc : Loc) : Complaint where
  category := .renderSetState
  reason := "Calling setState from useMemo may trigger an infinite loop"
  description := some ("Each time the memo callback is evaluated it will change state. This can cause a memoization dependency to change, running the memo function again and causing an infinite " ++
    "loop. Instead of setting state in useMemo(), prefer deriving the value during render. (https://react.dev/reference/react/useState)")
  notes := [(some loc, "Found setState() within useMemo()")]

def inRender (keyed : Bool) (loc : Loc) : Complaint where
  category := .renderSetState
  reason := "Cannot call setState during render"
  description := some ("Calling setState during render may trigger an infinite loop.\n* To reset state when other state/props change, " ++
    (if keyed then "use `const [state, setState] = useKeyedState(initialState, key)` to reset `state` when `key` changes."
      else "store the previous value in state and update conditionally: https://react.dev/reference/react/useState#storing-information-from-previous-renders") ++
    "\n* To derive data from other state/props, compute the derived data during render without using state")
  notes := [(some loc, "Found setState() in render")]

/-- What it says of `f`. The state are the variables of the functions that set a state whenever they are called. -/
partial def setsState {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) : StateM (TreeSet Nat) (List Complaint) := do
  let always := f.unconditionalBlocks
  let mut isInMemo := false
  let mut out := #[]
  for b in f.blocks do
    for i in b.instrs do
      let sets ← get
      match A.look i with
      | .load x => if sets.contains x.id then set (sets.insert i.lvalue.id)
      | .store _ x y => if sets.contains y.id then set ((sets.insert x.id).insert i.lvalue.id)
      | .function g | .objectMethod g =>
        let some g := A.inners[g]? | continue
        if (A.reads i).any fun x => A.types.isSetState x || sets.contains x.id then
          let found ← setsState A g.graph
          unless found.isEmpty do modify (·.insert i.lvalue.id)
      | .startMemoize .. => isInMemo := true
      | .finishMemoize .. => isInMemo := false
      | .call g _ =>
        if A.types.isSetState g || sets.contains g.id then
          if isInMemo then out := out.push (inMemo g.loc)
          else if always.contains b.id then out := out.push (inRender A.config.keyedState g.loc)
      | _ => pure ()
  return out.toList

def validateNoSetStateInRender {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) : List Complaint := ((setsState A f).run {}).1

end ReactCompiler.Validate
