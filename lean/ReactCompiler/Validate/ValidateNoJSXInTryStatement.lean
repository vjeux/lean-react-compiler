import ReactCompiler.Choose.Types

/-!
# validateNoJSXInTryStatement

React renders a component after the one that has made its element is done. So a `try` around the JSX catches nothing that the component throws (`ValidateNoJSXInTryStatement.ts`). This is advice.
-/

namespace ReactCompiler.Validate

open Choose

def validateNoJSXInTryStatement {Op Ask : Type} (C : Context Op Ask) (f : Graph.Function Op Ask) : List Complaint :=
  let (_, out) := f.blocks.foldl (init := (([] : List Nat), ([] : List Complaint))) fun (around, out) b =>
    let around := around.filter (· != b.id)
    let found : List Complaint := if around.isEmpty then [] else b.instrs.filterMap fun i => match C.look i with
      | .jsx .. | .jsxFragment .. => some {
          category := .errorBoundaries
          reason := "Avoid constructing JSX within try/catch"
          description := some ("React does not immediately render components when JSX is rendered, so any errors from this component will not be caught by the try/catch. To catch errors in rendering " ++
            "a given component, wrap that component in an error boundary. (https://react.dev/reference/react/Component#catching-rendering-errors-with-an-error-boundary)")
          notes := [(some i.loc, "Avoid constructing JSX within try/catch")] }
      | _ => none
    (match b.last with
      | .try _ _ handler _ => handler :: around
      | _ => around, out ++ found)
  out

end ReactCompiler.Validate
