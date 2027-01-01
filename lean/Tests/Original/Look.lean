import Tests.Original.Read
import ReactCompiler.Choose.AnalyseFunctions

/-!
# What the instructions of the original are

For the passes that choose the blocks (`ReactCompiler.Choose.Look`), and how the original writes the types of its values.
-/

namespace Tests.Original

open ReactCompiler ReactCompiler.Choose

/-- The arguments of a call, or the elements of an array. -/
def arguments : List String → List Place → List Arg
  | "hole" :: shape, xs => .hole :: arguments shape xs
  | "..." :: shape, x :: xs => .spread x :: arguments shape xs
  | _ :: shape, x :: xs => .one x :: arguments shape xs
  | _, _ => []

def afterPrefix (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def parts (isArray : Bool) : Nat → List String → List Place → List Part
  | n, "hole" :: shape, xs => parts isArray (n + 1) shape xs
  | n, "..." :: shape, x :: xs => .rest x :: parts isArray (n + 1) shape xs
  | n, s :: shape, x :: xs => .one (if isArray then some (toString n) else if s.startsWith "name " then some (afterPrefix s 5) else none) x :: parts isArray (n + 1) shape xs
  | _, _, _ => []

/-- The names that are computed, and the values. -/
def members : List String → List Place → List Place × List Place
  | "computed" :: shape, k :: x :: xs => let (ks, vs) := members shape xs; (k :: ks, x :: vs)
  | _ :: shape, x :: xs => let (ks, vs) := members shape xs; (ks, x :: vs)
  | _, _ => ([], [])

def attributes : List String → List Place → List (Option String × Place) × List Place
  | s :: shape, x :: xs => let (as, children) := attributes shape xs; ((if s == "..." then none else some s, x) :: as, children)
  | _, xs => ([], xs)

def binding : List String → Binding
  | ["ImportDefault", n, m, _] => .importDefault n m
  | ["ImportNamespace", n, m, _] => .importNamespace n m
  | ["ImportSpecifier", n, m, i] => .importSpecifier n m i
  | ["ModuleLocal", n, _, _] => .moduleLocal n
  | _ :: n :: _ => .global n
  | _ => default

def propertyOf : List String → Property
  | [n, "number"] => match n.toNat? with
    | some n => .index n
    | none => .name n
  | n :: _ => .name n
  | [] => .name ""

def loc? (s : String) : Option Loc := match s.splitOn " " with
  | [a, b] => do return ⟨← a.toNat?, ← b.toNat?⟩
  | _ => none

/-- The dependencies that somebody has given to `useMemo`. Only variables of the component are operands. -/
def given : List String → List Place → List Given
  | [], _ => []
  | s :: ss, xs =>
    let (kind, loc, path) := match s.splitOn "\n" with
      | kind :: loc :: path => (kind, (loc? loc).getD {}, path.map fun s => ({ property := .name (afterPrefix s 1), optional := s.startsWith "?" } : PathStep))
      | _ => ("", {}, [])
    if kind.startsWith "outside " then { root := .inr (afterPrefix kind 8), path, loc } :: given ss xs
    else match xs with
      | x :: xs => { root := .inl x, path, loc, isConstant := kind == "constant" } :: given ss xs
      | [] => []

def look (i : Graph.Instr Op) : Look := match i.action with
  | .load x => .load x
  | .store k x y => .store k x y
  | .declare k x => .declare k x
  | .op o xs kind targets => match o.kind, xs with
    | "DeclareContext", [x] => .declareContext (kindOf (o.shape.headD "")) x
    | "LoadContext", [x] => .loadContext x
    | "StoreContext", [x, y] => .storeContext (kindOf (o.shape.headD "")) x y
    | "PrefixUpdateContext", [x] | "PostfixUpdateContext", [x] => .updateContext x
    | "PrefixUpdateLocal", [x] | "PostfixUpdateLocal", [x] => .update (targets.headD default) x
    | "Destructure", [x] => .pattern kind (o.shape.head? == some "array") (parts (o.shape.head? == some "array") 0 o.shape.tail targets) x
    | "Primitive", _ => .primitive (match o.shape with | ["string", s] => some s | _ => none) (o.shape.head?.any ["undefined", "null"].contains)
    | "JSXText", _ => .jsxText
    | "BinaryExpression", [x, y] => .binary (o.shape.headD "") x y
    | "UnaryExpression", [x] => .unary (o.shape.headD "") x
    | "NewExpression", f :: xs => .new f (arguments o.shape xs)
    | "CallExpression", f :: xs => .call f (arguments o.shape xs)
    | "MethodCall", x :: m :: xs => .callMethod x m (arguments o.shape xs)
    | "TypeCastExpression", [x] => .typeCast x
    | "Await", [x] => .await x
    | "JsxExpression", xs => match o.shape, xs with
      | "." :: shape, tag :: xs => let (as, children) := attributes shape xs; .jsx (some tag) "" as children
      | name :: shape, xs => let (as, children) := attributes shape xs; .jsx none name as children
      | [], _ => .unsupported
    | "JsxFragment", xs => .jsxFragment xs
    | "ObjectExpression", xs => let (ks, vs) := members o.shape xs; .object ks vs
    | "ArrayExpression", xs => .array (arguments o.shape xs)
    | "ObjectMethod", _ => .objectMethod (o.function.getD 0)
    | "FunctionExpression", _ => .function (o.function.getD 0)
    | "RegExpLiteral", _ => .regExp
    | "MetaProperty", _ => .metaProperty
    | "PropertyStore", [x, y] => .storeProperty x (propertyOf o.shape) y
    | "PropertyLoad", [x] => .loadProperty x (propertyOf o.shape)
    | "PropertyDelete", [x] => .deleteProperty x (propertyOf o.shape)
    | "ComputedStore", [x, k, y] => .storeElement x k y
    | "ComputedLoad", [x, k] => .loadElement x k
    | "ComputedDelete", [x, k] => .deleteElement x k
    | "LoadGlobal", _ => .loadGlobal (binding o.shape)
    | "StoreGlobal", [x] => .storeGlobal (o.shape.headD "") x
    | "TaggedTemplateExpression", [x] => .taggedTemplate x
    | "TemplateLiteral", xs => .template xs
    | "GetIterator", [x] => .getIterator x
    | "IteratorNext", [x, y] => .iteratorNext x y
    | "NextPropertyOf", [x] => .nextPropertyOf x
    | "StartMemoize", xs => .startMemoize ((o.shape.headD "").toNat!) (given (o.shape.drop 2) xs) (loc? (o.shape[1]?.getD ""))
    | "FinishMemoize", [x] => .finishMemoize ((o.shape.headD "").toNat!) x
    | "Debugger", _ => .debugger
    | _, _ => .unsupported

/-- What the original leaves out when nobody uses the value. -/
def idle : List String :=
  ["ArrayExpression", "BinaryExpression", "ComputedLoad", "ObjectMethod", "FunctionExpression", "LoadLocal", "JsxExpression", "JsxFragment", "JSXText", "LoadGlobal", "MetaProperty", "ObjectExpression",
   "Primitive", "PropertyLoad", "TemplateLiteral", "TypeCastExpression", "UnaryExpression", "PostfixUpdateLocal", "PrefixUpdateLocal", "RegExpLiteral", "Destructure"]

def Stage.context (s : Stage) : Context Op Ask where
  look := look
  function n := s.functions[n]?
  name := let names : Std.TreeMap Nat String := s.vars.foldl (fun m _ v => match v.name with | some n => if n.startsWith "#" then m else m.insert v.decl n | none => m) {}
    fun d => names[d]?
  idle o := idle.contains o.kind

/-- The scopes as tables. -/
def Stage.scopeTable (s : Stage) : Scopes where
  of := .ofList (s.vars.toList.filterMap fun (x, v) => v.scope.map (x, ·))
  origin := .ofList (s.vars.toList.filterMap fun (x, v) => v.owner.map (x, ·))
  ranges := .ofList (s.scopes.map fun (c, a, b) => (c, (⟨a, b⟩ : Range)))

/-- The variables whose value can be another one next time. -/
def Stage.reactive (s : Stage) : Std.TreeSet Nat := s.functions.foldl (init := {}) fun m _ f => f.places.foldl (fun m x => if x.reactive then m.insert x.id else m) m

/-- The options of a file. -/
def configOf (on : List String) : Config where
  preserveManualMemoization := on.contains "enablePreserveExistingMemoizationGuarantees"
  hooksFollowRules := on.contains "enableAssumeHooksFollowRulesOfReact"
  freezeFunctions := on.contains "enableTransitivelyFreezeFunctionExpressions"
  refsByName := on.contains "enableTreatRefLikeIdentifiersAsRefs"
  settersByName := on.contains "enableTreatSetIdentifiersAsStateSetters"
  macros := on.filterMap fun s => if s.startsWith "customMacros " then some (afterPrefix s 13) else none
  keyedState := on.contains "enableUseKeyedState"
  hiddenCode := false
  validateHooksUsage := on.contains "validateHooksUsage"
  validateRefAccessDuringRender := on.contains "validateRefAccessDuringRender"
  validateNoSetStateInRender := on.contains "validateNoSetStateInRender"
  validateExhaustiveMemoizationDependencies := on.contains "validateExhaustiveMemoizationDependencies"
  validateExhaustiveEffectDependencies := if on.contains "validateExhaustiveEffectDependencies all" then .all else if on.contains "validateExhaustiveEffectDependencies missing-only" then .missing
    else if on.contains "validateExhaustiveEffectDependencies extra-only" then .extra else .off
  validateNoImpureFunctionsInRender := on.contains "validateNoImpureFunctionsInRender"
  validateNoCapitalizedCalls := if on.contains "validateNoCapitalizedCalls" then some (on.filterMap fun s => if s.startsWith "validateNoCapitalizedCalls " then some (afterPrefix s 27) else none) else none
  validateNoJSXInTryStatements := on.contains "validateNoJSXInTryStatements"
  validateStaticComponents := on.contains "validateStaticComponents"

/-- A number that no variable of the function or of those within it has. -/
def Stage.next (s : Stage) : Nat := s.functions.foldl (fun n _ f => (f.returns :: f.places).foldl (fun n x => max n (max x.id x.decl + 1)) n) 0

/-! ## Types as text -/

def effectText : Effect → String
  | .unknown => "" | .freeze => "freeze" | .read => "read" | .capture => "capture" | .mutateIteratorMaybe => "mutate-iterator?" | .mutateMaybe => "mutate?" | .mutate => "mutate" | .store => "store"

def valueText : ValueKind → String
  | .maybeFrozen => "maybefrozen" | .frozen => "frozen" | .primitive => "primitive" | .global => "global" | .mutable => "mutable" | .context => "context"

def signatureText (c : Call) : String :=
  "{" ++ ",".intercalate [" ".intercalate (c.params.map effectText), (c.rest.map effectText).getD "", effectText c.callee, valueText c.value, c.hook.getD ""] ++ "}"

partial def typeText (t : Types) : Ty → (depth : Nat := 0) → String
  | .primitive, _ => "Primitive"
  | .poly, _ => "Poly"
  | .method, _ => "ObjectMethod"
  | .var _, _ => "Type"
  | .object s, _ => "Object " ++ match s with
    | none => ""
    | some s => if s == "globalThis.React" || s.contains '-' then "?" else if s.startsWith "globalThis." then afterPrefix s 11 else s
  | .function s r c, d => (if c then "new " else "") ++ "Function" ++ ((t.signature? (.function s r c)).map signatureText).getD "" ++ "(" ++ (if d > 9 then "..." else typeText t r (d + 1)) ++ ")"
  | .phi ts, d => "Phi[" ++ (if d > 9 then "..." else ", ".intercalate (ts.map fun u => typeText t u (d + 1))) ++ "]"
  | .property .., _ => "Property"

/-! ## Effects as text -/

def reasonText : Reason → String
  | .global => "global" | .jsxCaptured => "jsx-captured" | .hookCaptured => "hook-captured" | .hookReturn => "hook-return" | .effect => "effect" | .knownReturnSignature => "known-return-signature"
  | .context => "context" | .state => "state" | .reducerState => "reducer-state" | .reactiveFunctionArgument => "reactive-function-argument" | .other => "other"

def argText : Arg → String
  | .one x => toString x.id | .spread x => s!"...{x.id}" | .hole => "_"

def fxText : Fx → String
  | .create x v r => s!"create {x.id} {valueText v} {reasonText r}"
  | .createFrom x y => s!"CreateFrom {x.id} {y.id}"
  | .createFunction cs _ x => s!"function {x.id} [{" ".intercalate (cs.map fun c => toString c.id)}]"
  | .assign x y => s!"Assign {x.id} {y.id}"
  | .alias x y => s!"Alias {x.id} {y.id}"
  | .maybeAlias x y => s!"MaybeAlias {x.id} {y.id}"
  | .capture x y => s!"Capture {x.id} {y.id}"
  | .immutableCapture x y => s!"ImmutableCapture {x.id} {y.id}"
  | .apply r f _ args x _ _ => s!"apply {r.id} {f.id} [{" ".intercalate (args.map argText)}] {x.id}"
  | .freeze x r again => s!"freeze {x.id} {reasonText r}{if again then " again" else ""}"
  | .mutate .plain false x _ => s!"Mutate {x.id}"
  | .mutate .plain true x _ => s!"MutateConditionally {x.id}"
  | .mutate .transitive false x _ => s!"MutateTransitive {x.id}"
  | .mutate .transitive true x _ => s!"MutateTransitiveConditionally {x.id}"
  | .mutateFrozen x _ => s!"MutateFrozen {x.id}"
  | .mutateGlobal x _ => s!"MutateGlobal {x.id}"
  | .impure x _ => s!"Impure {x.id}"
  | .render x => s!"Render {x.id}"

/-- With `_` for each number that no variable of the function has. -/
def Stage.known (s : Stage) (effect : String) : String :=
  " ".intercalate ((effect.splitOn " ").map fun w =>
    let digits := String.ofList (w.toList.filter Char.isDigit)
    match digits.toNat? with
    | some n => if s.vars.contains n then w else "_"
    | none => w)

end Tests.Original
