import ReactCompiler.Choose.InferTypes

/-!
# validateNoCapitalizedCalls

A function with a capital letter is a component, and components are written as JSX, and not called (`ValidateNoCapitalizedCalls.ts`). This is only on when somebody asks for it.
-/

namespace ReactCompiler.Validate

open Std (TreeMap)
open Choose

def isCapital (name : String) : Bool := name.toList.head?.any fun c => 'A' ≤ c && c ≤ 'Z'

/-- `allowed` are the names with a capital letter that are none. -/
def validateNoCapitalizedCalls {Op Ask : Type} (C : Context Op Ask) (allowed : String → Bool) (f : Graph.Function Op Ask) : List Complaint :=
  let (_, _, out) := (f.blocks.flatMap Graph.Block.instrs).foldl (init := (({} : TreeMap Nat String), ({} : TreeMap Nat String), ([] : List Complaint))) fun (globals, properties, out) i =>
    let bad (name : String) : Complaint := .at .capitalizedCalls ("Capitalized functions are reserved for components, which must be invoked with JSX. If this is a component, render it with JSX. " ++
      "Otherwise, ensure that it has no hook calls and rename it to begin with a lowercase letter. Alternatively, if you know for a fact that this function is not a component, you can allowlist it " ++
      "via the compiler config") i.loc (some s!"{name} may be a component")
    match C.look i with
    | .loadGlobal b => (if isCapital b.name && b.name.toUpper != b.name && !allowed b.name then globals.insert i.lvalue.id b.name else globals, properties, out)
    | .loadProperty _ (.name n) => (globals, if isCapital n then properties.insert i.lvalue.id n else properties, out)
    | .call g _ => (globals, properties, ((globals[g.id]?).map bad).toList ++ out)
    | .callMethod _ g _ => (globals, properties, ((properties[g.id]?).map bad).toList ++ out)
    | _ => (globals, properties, out)
  out.reverse

end ReactCompiler.Validate
