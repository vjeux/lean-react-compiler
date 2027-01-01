import ReactCompiler.Choose.Types
import Std.Data.TreeMap

/-!
# What is known of JavaScript's and React's functions

React Compiler's tables (`ObjectShape.ts`, `Globals.ts`, `DefaultModuleTypeProvider.ts`): for the functions and objects that it knows, what a call gives, and what it does with its arguments.
It knows no others, and expects everything of them.
-/

namespace ReactCompiler.Choose

/-- What something is, and what one gets from it by a name. -/
inductive Entry where
  /-- A value of this type. -/
  | is (type : Ty)
  /-- A function or a constructor. It can have properties, too. -/
  | does (call : Call) (isConstructor : Bool) (members : List (String × Entry))
  /-- An object with these properties. -/
  | has (members : List (String × Entry))
deriving Inhabited

namespace Shapes

open Effect

def fn (call : Call) : Entry := .does call false []

/-! ## Calls that are alike -/

/-- It changes what it can: the object and the arguments. `map` and others change something only when the function that they get does. -/
def runs (returns : Ty) (value : ValueKind) : Call := { rest := some mutateMaybe, callee := mutateMaybe, returns, value, noAlias := true, changesOnlyForArgs := true }

/-- It changes the object, and puts its arguments into it. -/
def puts (params : List Effect) (returns : Ty) (value : ValueKind := .mutable) : Call := { params, rest := none, callee := store, returns, value }

/-- It gives something out of the object. -/
def takes (params : List Effect := []) (returns : Ty := .poly) (value : ValueKind := .mutable) : Call := { params, rest := none, callee := capture, returns, value }

/-- A hook. What it gets isn't changed any more. -/
def hook (name : String) (returns : Ty := .poly) (reason : Reason := .other) : Call := { rest := some freeze, returns, value := .frozen, reason, hook := some name }

/-- A function that React gives, such as the setter of a state. -/
def setter : Call := { rest := some freeze }

def arrayOf : Ty := .object "BuiltInArray"

/-- For the numbers in an `Aliasing`. -/
def v (id : Nat) : Place := { id }

/-! ## Objects and functions with a name -/

/-- The result of `a.map(f)`: `f` gets what is in `a`, and what it gives is in the new array. -/
def mapping : Aliasing := .mk 0 [1] none 2 [3, 4, 5] [
  .create (v 2) .mutable .knownReturnSignature, .createFrom (v 0) (v 3), .create (v 5) .primitive .knownReturnSignature,
  .apply (v 5) (v 1) false [.one (v 3), .hole, .one (v 0)] (v 4) none {}, .capture (v 4) (v 2)]

def named : List (String × Entry) := [
  ("BuiltInProps", .has [("ref", .is (.object "BuiltInUseRefId"))]),
  ("BuiltInArray", .has [
    ("length", .is .primitive),
    ("indexOf", fn {}), ("includes", fn {}), ("pop", fn (puts [] .poly)), ("at", fn (takes [read])),
    ("concat", fn { rest := some capture, callee := capture, returns := arrayOf, value := .mutable }),
    ("push", fn { rest := some capture, callee := store, aliasing := some (.mk 0 [] (some 1) 2 [] [
      .mutate .plain false (v 0), .capture (v 1) (v 0), .create (v 2) .primitive .knownReturnSignature]) }),
    ("slice", fn { callee := capture, returns := arrayOf, value := .mutable }),
    ("map", fn { runs arrayOf .mutable with aliasing := some mapping }),
    ("flatMap", fn (runs arrayOf .mutable)), ("filter", fn (runs arrayOf .mutable)), ("every", fn (runs .primitive .primitive)), ("some", fn (runs .primitive .primitive)),
    ("find", fn (runs .poly .mutable)), ("findIndex", fn (runs .primitive .primitive)), ("join", fn {})]),
  ("BuiltInObject", .has [("toString", fn { rest := none })]),
  ("BuiltInSet", .has [
    ("size", .is .primitive),
    ("add", fn { puts [capture] (.object "BuiltInSet") with aliasing := some (.mk 0 [] (some 1) 2 [] [.assign (v 0) (v 2), .mutate .plain false (v 0), .capture (v 1) (v 0)]) }),
    ("clear", fn (puts [] .primitive .primitive)), ("delete", fn (puts [read] .primitive .primitive)), ("has", fn { params := [read], rest := none }),
    ("difference", fn (takes [capture] (.object "BuiltInSet"))), ("union", fn (takes [capture] (.object "BuiltInSet"))),
    ("symmetricalDifference", fn (takes [capture] (.object "BuiltInSet"))),
    ("isSubsetOf", fn { params := [read], rest := none }), ("isSupersetOf", fn { params := [read], rest := none }), ("forEach", fn (runs .primitive .primitive)),
    ("entries", fn takes), ("keys", fn takes), ("values", fn takes)]),
  ("BuiltInMap", .has [
    ("size", .is .primitive),
    ("clear", fn (puts [] .primitive .primitive)), ("delete", fn (puts [read] .primitive .primitive)), ("get", fn (takes [read])), ("has", fn { params := [read], rest := none }),
    ("set", fn (puts [capture, capture] (.object "BuiltInMap"))), ("forEach", fn (runs .primitive .primitive)),
    ("entries", fn takes), ("keys", fn takes), ("values", fn takes)]),
  ("BuiltInWeakSet", .has [
    ("add", fn (puts [capture] (.object "BuiltInWeakSet"))), ("delete", fn (puts [read] .primitive .primitive)), ("has", fn { params := [read], rest := none })]),
  ("BuiltInWeakMap", .has [
    ("delete", fn (puts [read] .primitive .primitive)), ("get", fn (takes [read])), ("has", fn { params := [read], rest := none }),
    ("set", fn (puts [capture, capture] (.object "BuiltInWeakMap")))]),
  ("BuiltInSetState", fn setter),
  ("BuiltInUseState", .has [("0", .is .poly), ("1", .is (.function "BuiltInSetState" .primitive))]),
  ("BuiltInStartTransition", fn { rest := none }),
  ("BuiltInUseTransition", .has [("0", .is .primitive), ("1", .is (.function "BuiltInStartTransition" .primitive))]),
  ("BuiltInSetOptimistic", fn setter),
  ("BuiltInUseOptimistic", .has [("0", .is .poly), ("1", .is (.function "BuiltInSetOptimistic" .primitive))]),
  ("BuiltInSetActionState", fn setter),
  ("BuiltInUseActionState", .has [("0", .is .poly), ("1", .is (.function "BuiltInSetActionState" .primitive))]),
  ("BuiltInDispatch", fn setter),
  ("BuiltInUseReducer", .has [("0", .is .poly), ("1", .is (.function "BuiltInDispatch" .primitive))]),
  ("BuiltInUseRefId", .has [("current", .is (.object "BuiltInRefValue"))]),
  ("BuiltInRefValue", .has [("*", .is (.object "BuiltInRefValue"))]),
  ("BuiltInEffectEventFunction", fn { rest := some mutateMaybe, callee := mutateMaybe, returns := .poly, value := .mutable }),
  -- data that nobody changes
  ("BuiltInMixedReadonly", .has [
    ("toString", fn {}), ("indexOf", fn {}), ("includes", fn {}), ("at", fn (takes [read] (.object "BuiltInMixedReadonly") .frozen)),
    ("map", fn { rest := some mutateMaybe, callee := mutateMaybe, returns := arrayOf, value := .mutable, noAlias := true }),
    ("flatMap", fn { rest := some mutateMaybe, callee := mutateMaybe, returns := arrayOf, value := .mutable, noAlias := true }),
    ("filter", fn { rest := some mutateMaybe, callee := mutateMaybe, returns := arrayOf, value := .mutable, noAlias := true }),
    ("concat", fn { rest := some capture, callee := capture, returns := arrayOf, value := .mutable }),
    ("slice", fn { callee := capture, returns := arrayOf, value := .mutable }),
    ("every", fn (runs .primitive .primitive)), ("some", fn (runs .primitive .primitive)), ("find", fn (runs (.object "BuiltInMixedReadonly") .frozen)),
    ("findIndex", fn (runs .primitive .primitive)), ("join", fn {}), ("*", .is (.object "BuiltInMixedReadonly"))]),
  ("BuiltInJsx", .has []),
  ("BuiltInFunction", .has []),
  -- hooks that the compiler doesn't know
  ("DefaultMutatingHook", fn { rest := some mutateMaybe, returns := .poly, value := .mutable, hook := some "Custom" }),
  ("DefaultNonmutatingHook", fn { hook "Custom" with aliasing := some (.mk 0 [] (some 1) 2 [] [.freeze (v 1) .hookCaptured, .create (v 2) .frozen .hookReturn, .alias (v 1) (v 2)]) }),
  ("BuiltInUseContextHook", fn { returns := .poly, value := .frozen, reason := .context, hook := some "useContext" }),
  ("BuiltInUseEffectHook", fn { hook "useEffect" .primitive with aliasing := some (.mk 0 [] (some 1) 2 [3] [
    .freeze (v 1) .effect, .create (v 3) .frozen .knownReturnSignature, .capture (v 1) (v 3), .create (v 2) .primitive .knownReturnSignature]) }),
  ("BuiltInUseLayoutEffectHook", fn (hook "useLayoutEffect")),
  ("BuiltInUseInsertionEffectHook", fn (hook "useInsertionEffect")),
  ("BuiltInUseOperator", fn { rest := some freeze, returns := .poly, value := .frozen }),
  ("BuiltInUseEffectEvent", fn (hook "useEffectEvent" (.function "BuiltInEffectEventFunction" .poly)))]

/-! ## Globals -/

/-- A constructor that gets something to go over. -/
def collects (shape : String) : Entry := .does { params := [mutateIteratorMaybe], rest := none, returns := .object shape, value := .mutable } true []

/-- A constructor that gets a function for later. -/
def observer (params : List Effect) : Entry := .does { params, rest := none, returns := .poly, value := .mutable } true []

def impure (name : String) : Call := { returns := .poly, value := .mutable, impure := true, name := some name }

def hooks : List (String × Entry) := [
  ("useContext", .is (.function "BuiltInUseContextHook" .poly)), ("useState", fn (hook "useState" (.object "BuiltInUseState") .state)),
  ("useActionState", fn (hook "useActionState" (.object "BuiltInUseActionState") .state)), ("useReducer", fn (hook "useReducer" (.object "BuiltInUseReducer") .reducerState)),
  ("useRef", fn { rest := some capture, returns := .object "BuiltInUseRefId", value := .mutable, hook := some "useRef" }), ("useImperativeHandle", fn (hook "useImperativeHandle" .primitive)),
  ("useMemo", fn (hook "useMemo")), ("useCallback", fn (hook "useCallback")), ("useEffect", .is (.function "BuiltInUseEffectHook" .primitive)),
  ("useLayoutEffect", .is (.function "BuiltInUseLayoutEffectHook" .poly)), ("useInsertionEffect", .is (.function "BuiltInUseInsertionEffectHook" .poly)),
  ("useTransition", fn { hook "useTransition" (.object "BuiltInUseTransition") with rest := none }), ("useOptimistic", fn (hook "useOptimistic" (.object "BuiltInUseOptimistic") .state)),
  ("use", .is (.function "BuiltInUseOperator" .poly)), ("useEffectEvent", .is (.function "BuiltInUseEffectEvent" (.function "BuiltInEffectEventFunction" .poly)))]

def typed : List (String × Entry) := [
  ("Object", .has [
    ("keys", fn { params := [read], rest := none, returns := arrayOf, value := .mutable,
                     aliasing := some (.mk 0 [1] none 2 [] [.create (v 2) .mutable .knownReturnSignature, .immutableCapture (v 1) (v 2)]) }),
    ("fromEntries", fn { params := [mutateMaybe], rest := none, returns := .object "BuiltInObject", value := .mutable }),
    ("entries", fn { params := [capture], rest := none, returns := arrayOf, value := .mutable,
                        aliasing := some (.mk 0 [1] none 2 [] [.create (v 2) .mutable .knownReturnSignature, .capture (v 1) (v 2)]) }),
    ("values", fn { params := [capture], rest := none, returns := arrayOf, value := .mutable,
                       aliasing := some (.mk 0 [1] none 2 [] [.create (v 2) .mutable .knownReturnSignature, .capture (v 1) (v 2)]) })]),
  ("Array", .has [
    ("isArray", fn { params := [read], rest := none }),
    ("from", fn { params := [mutateIteratorMaybe, mutateMaybe, mutateMaybe], returns := arrayOf, value := .mutable }), ("of", fn { returns := arrayOf, value := .mutable })]),
  ("performance", .has [("now", fn (impure "performance.now"))]),
  ("Date", .does { impure "Date" with impureIfNoArgs := true } false [("now", fn (impure "Date.now"))]),
  ("Math", .has (("PI", .is .primitive) :: ("random", fn (impure "Math.random")) :: ["max", "min", "trunc", "ceil", "floor", "pow"].map (·, fn {}))),
  ("console", .has (["error", "info", "log", "table", "trace", "warn"].map (·, fn {}))),
  ("Infinity", .is .primitive), ("NaN", .is .primitive),
  ("Map", collects "BuiltInMap"), ("Set", collects "BuiltInSet"), ("WeakMap", collects "BuiltInWeakMap"), ("WeakSet", collects "BuiltInWeakSet"),
  ("IntersectionObserver", observer [freeze, read]), ("ResizeObserver", observer [freeze]), ("MutationObserver", observer [freeze]), ("PerformanceObserver", observer [freeze]),
  ("ReportingObserver", observer [freeze, read])] ++
  ["Boolean", "Number", "String", "parseInt", "parseFloat", "isNaN", "isFinite", "encodeURI", "encodeURIComponent", "decodeURI", "decodeURIComponent"].map (·, fn {}) ++ [
  ("React", .has (hooks ++ [
    ("createElement", fn { setter with returns := .poly, value := .frozen }), ("cloneElement", fn { setter with returns := .poly, value := .frozen }),
    ("createRef", fn { rest := some capture, returns := .object "BuiltInUseRefId", value := .mutable })])),
  ("_jsx", fn { setter with returns := .poly, value := .frozen })]

/-- Of these it's only known that they are there. -/
def untyped : List String := [
  "Function", "RegExp", "Error", "TypeError", "RangeError", "ReferenceError", "SyntaxError", "URIError", "EvalError", "DataView", "Float32Array", "Float64Array", "Int8Array", "Int16Array",
  "Int32Array", "Uint8Array", "Uint8ClampedArray", "Uint16Array", "Uint32Array", "ArrayBuffer", "JSON", "eval"]

/-! ## Modules -/

def incompatible (api : String) : Call := { hook "Custom" with rest := some read, incompatible := some s!"{api} API returns functions that cannot be memoized safely" }

/-- Modules whose functions are known, because they don't keep the Rules of React. -/
def modules : List (String × Entry) := [
  ("react-hook-form", .has [("useForm", fn (hook "Custom" (.object "react-hook-form.useForm()")))]),
  ("react-hook-form.useForm()", .has [
    ("watch", fn { returns := .poly, value := .mutable, incompatible := some "React Hook Form's `useForm()` API returns a `watch()` function which cannot be memoized safely." })]),
  ("@tanstack/react-table", .has [("useReactTable", fn (incompatible "TanStack Table's `useReactTable()`"))]),
  ("@tanstack/react-virtual", .has [
    ("useVirtualizer", fn (incompatible "TanStack Virtual's `useVirtualizer()`")),
    ("useWindowVirtualizer", fn (incompatible "TanStack Virtual's `useWindowVirtualizer()`"))]),
  ("react-native", .has [("PanResponder", .has [
    ("create", fn { params := [freeze], rest := none, returns := .poly, value := .frozen,
                       aliasing := some (.mk 0 [1] none 2 [] [.freeze (v 1) .knownReturnSignature, .create (v 2) .frozen .knownReturnSignature, .immutableCapture (v 1) (v 2)]) })])])]

/-! ## The tables -/

open Std (TreeMap)

abbrev Table := TreeMap String Shape

/-- The type of something, and all that is in it added to the table. What has no name of its own is called after where it is. -/
partial def add (name : String) (t : Table) : Entry → Ty × Table
  | .is type => (type, t)
  | .does call isConstructor members =>
    let (properties, t) := addAll name t members
    (.function (some name) call.returns isConstructor, t.insert name { properties, function := some call.signature })
  | .has members =>
    let (properties, t) := addAll name t members
    (.object (some name), t.insert name { properties })
where addAll (name : String) (t : Table) (members : List (String × Entry)) : List (String × Ty) × Table :=
  let (out, t) := members.foldl (init := (([] : List (String × Ty)), t)) fun (out, t) (k, m) =>
    let (type, t) := add s!"{name}.{k}" t m
    ((k, type) :: out, t)
  (out.reverse, t)

/-- All shapes, and the types of the globals. -/
def tables : Table × TreeMap String Ty :=
  let t := (named ++ modules).foldl (fun t (name, k) => (add name t k).2) ({} : Table)
  let (own, t) := add.addAll "globalThis" t typed
  let (react, t) := add.addAll "react" t hooks
  (["globalThis", "global"].foldl (fun t n => t.insert n { properties := own }) t, .ofList (untyped.map (·, .poly) ++ react ++ own ++ ["globalThis", "global"].map fun n => (n, .object n)))

end Shapes

end ReactCompiler.Choose
