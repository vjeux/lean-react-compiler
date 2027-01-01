import ReactCompiler.Validate.ValidateExhaustiveDependencies
import ReactCompiler.Validate.ValidateHooksUsage
import ReactCompiler.Validate.ValidateLocalsNotReassignedAfterRender
import ReactCompiler.Validate.ValidateNoCapitalizedCalls
import ReactCompiler.Validate.ValidateNoFreezingKnownMutableFunctions
import ReactCompiler.Validate.ValidateNoJSXInTryStatement
import ReactCompiler.Validate.ValidateNoRefAccessInRender
import ReactCompiler.Validate.ValidateNoSetStateInRender
import ReactCompiler.Validate.ValidateStaticComponents

/-!
# All mistakes that are looked for

In the order of React Compiler (`Pipeline.ts`), each as far as the options want it.
-/

namespace ReactCompiler.Validate

open Choose

/-- What can be said after `inferTypes`. -/
def early {Op Ask : Type} (config : Config) (C : Context Op Ask) (types : Types) (f : Graph.Function Op Ask) : List Complaint :=
  (if config.validateHooksUsage then validateHooksUsage C types f else []) ++
  match config.validateNoCapitalizedCalls with
  | some names => validateNoCapitalizedCalls C (fun n => Shapes.tables.2.contains n || names.contains n) f
  | none => []

/-- What can be said after `inferMutationAliasingRanges`, beside what that one finds itself. `doings` are the effects of its instructions. -/
def late {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) (doings : Doings) : Except Refusal (List Complaint) := do
  let refs ← if A.config.validateRefAccessDuringRender then validateNoRefAccessInRender A f doings else pure []
  return validateLocalsNotReassignedAfterRender A f doings ++ refs ++ (if A.config.validateNoSetStateInRender then validateNoSetStateInRender A f else []) ++
    validateNoFreezingKnownMutableFunctions A f doings

/-- What can be said after `inferReactivePlaces`, which has found the variables in `reactive`. -/
def last {Op Ask : Type} (A : Analysis Op Ask) (reactive : Nat → Bool) (f : Graph.Function Op Ask) : List Complaint := validateExhaustiveDependencies A reactive f

/-- What is no mistake, and mostly better in another way. -/
def advice {Op Ask : Type} (config : Config) (C : Context Op Ask) (f : Graph.Function Op Ask) : List Complaint :=
  (if config.validateNoJSXInTryStatements then validateNoJSXInTryStatement C f else []) ++ if config.validateStaticComponents then validateStaticComponents C f else []

end ReactCompiler.Validate
