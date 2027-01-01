import ReactCompiler.Choose.Shapes

/-!
# inferTypes

What kind of value each variable has, as far as the function itself and what is known of React and JavaScript say (`InferTypes.ts`). Every instruction gives some equations between types, and
unification solves them.

What the original knows of Reanimated isn't here, and nobody can give it types for other modules.
-/

namespace ReactCompiler.Choose

open Std (TreeMap)

/-- What is known of the values of a function and those within it. -/
structure Types where
  shapes : Shapes.Table
  /-- By the number of the variable. What a function returns is that of its `returns`. Some of it is guessed from how something is used: of `a + b` that neither of them is an object. -/
  of : TreeMap Nat Ty := {}
  /-- The same without guesses: only what follows from how a value was made. -/
  sure : TreeMap Nat Ty := {}
deriving Inhabited

namespace Types

def get (t : Types) (x : Place) : Ty := t.of.getD x.id (.var x.id)

/-- Without what is guessed. -/
def certain (t : Types) : Types := { t with of := t.sure }

def signature? (t : Types) : Ty → Option Call
  | .function (some s) _ _ => (t.shapes[s]?.bind Shape.function).map Signature.call
  | _ => none

/-- Which hook it is. -/
def hook? (t : Types) (x : Place) : Option String := (t.signature? (t.get x)).bind Call.hook

def hasShape (t : Types) (x : Place) (s : String) : Bool := match t.get x with
  | .object (some s') => s == s'
  | _ => false

def isPrimitive (t : Types) (x : Place) : Bool := t.get x matches .primitive

def isJsx (t : Types) (x : Place) : Bool := t.hasShape x "BuiltInJsx"

def isArray (t : Types) (x : Place) : Bool := t.hasShape x "BuiltInArray"

/-- A function that is known by this name. -/
def isFunction (t : Types) (x : Place) (s : String) : Bool := match t.get x with
  | .function (some s') _ _ => s == s'
  | _ => false

/-- What one gets from `useState` to write the state. -/
def isSetState (t : Types) (x : Place) : Bool := t.isFunction x "BuiltInSetState"

/-- Going over it changes nothing. -/
def isCollection (t : Types) (x : Place) : Bool := t.isArray x || t.hasShape x "BuiltInSet" || t.hasShape x "BuiltInMap"

def isRef (t : Types) (x : Place) : Bool := t.hasShape x "BuiltInUseRefId"

def isRefValue (t : Types) (x : Place) : Bool := t.hasShape x "BuiltInRefValue"

def isRefOrValue (t : Types) (x : Place) : Bool := t.isRef x || t.isRefValue x

/-- What is the same one in each render, unless somebody has chosen between two: a ref, and what sets a state. -/
def isStable (t : Types) (x : Place) : Bool :=
  t.isRef x || ["BuiltInSetState", "BuiltInSetActionState", "BuiltInDispatch", "BuiltInStartTransition", "BuiltInSetOptimistic"].any (t.isFunction x)

/-- `use` from React. -/
def isUse (t : Types) (x : Place) : Bool := match t.get x with
  | .function (some s) _ _ => s == "BuiltInUseOperator"
  | _ => false

end Types

namespace InferTypes

open Types

structure State where
  shapes : Shapes.Table
  globals : TreeMap String Ty
  known : TreeMap Nat Ty := {}
  /-- The first number for a type that isn't a variable's. -/
  next : Nat

abbrev M := StateT State (Except String)

def fresh : M Ty := modifyGet fun s => (.var s.next, { s with next := s.next + 1 })

/-- As React Compiler compares them: two types `phi` or `property` are never the same. -/
def same : Ty → Ty → Bool
  | .primitive, .primitive | .poly, .poly | .method, .method => true
  | .var a, .var b => a == b
  | .object a, .object b => a == b
  | .function _ a _, .function _ b _ => same a b
  | _, _ => false

section
variable (config : Config)

def customHook : Ty := if config.hooksFollowRules then .function "DefaultNonmutatingHook" .poly else .function "DefaultMutatingHook" .poly

def hookNamed (names : List String) : Option Ty := if names.any isHookName then some (customHook config) else none

/-- What one gets from a value by a name, or by any one. -/
def property (shapes : Shapes.Table) (object : Ty) (name : Option Property) : Option Ty :=
  let hook := match name with
    | some (.name n) => hookNamed config [n]
    | _ => none
  let shape : Option String := match object with
    | .object s | .function s _ _ => s
    | _ => none
  match shape.bind (shapes[·]?), name with
  | some s, some (.name n) => (s.properties.lookup n <|> s.properties.lookup "*") <|> hook
  | some s, _ => s.properties.lookup "*"
  | none, _ => hook

def isReact (module : String) : Bool := module.toLower == "react" || module.toLower == "react-dom"

def global (s : State) : Binding → Option Ty
  | .moduleLocal n => hookNamed config [n]
  | .global n => s.globals[n]? <|> hookNamed config [n]
  | .importSpecifier n module imported =>
    if isReact module then s.globals[imported]? <|> hookNamed config [imported, n]
    else (if s.shapes.contains module then property config s.shapes (.object module) (some (.name imported)) else none) <|> hookNamed config [imported, n]
  | .importDefault n module => if isReact module then s.globals[n]? <|> hookNamed config [n]
    else (if s.shapes.contains module then property config s.shapes (.object module) (some (.name "default")) else none) <|> hookNamed config [n]
  | .importNamespace n module => if isReact module then s.globals[n]? <|> hookNamed config [n]
    else if s.shapes.contains module then some (.object module) else hookNamed config [n]

/-- `ref`, or a name that ends with `Ref`. -/
def isRefName (name : String) : Bool :=
  let cs := name.toList
  name == "ref" || (cs.length > 3 && name.endsWith "Ref" && cs.all (fun c => c.isAlphanum || c == '$' || c == '_') && !cs.head!.isDigit)

/-! ## Unification -/

/-- With all that is known filled in. -/
partial def resolve (known : TreeMap Nat Ty) : Ty → Ty
  | .var v => match known[v]? with
    | some t => resolve known t
    | none => .var v
  | .phi ts => .phi (ts.map (resolve known))
  | .function s r c => .function s (resolve known r) c
  | t => t

partial def occurs (known : TreeMap Nat Ty) (v : Nat) : Ty → Bool
  | .var w => v == w || (known[w]?).any (occurs known v)
  | .phi ts => ts.any (occurs known v)
  | .function _ r _ => occurs known v r
  | _ => false

/-- The type without `v` in itself, where that is only one of several. -/
partial def without (v : Nat) : Ty → OptionT M Ty
  | .phi ts => do
    let ts ← ts.filterMapM fun t => match t with
      | .var w => if v == w then return none else some <$> without v t
      | t => some <$> without v t
    return .phi ts
  | .var w => do
    match resolve (← getThe State).known (.var w) with
    | .var u => if u == w then return .var w else some' w (← without v (.var u))
    | t => some' w (← without v t)
  | .property o n p => do return .property (← without v (resolve (← getThe State).known o)) n p
  | .function s r c => do return .function s (← without v (resolve (← getThe State).known r)) c
  | t => return t
where some' (w : Nat) (t : Ty) : OptionT M Ty := do
  modifyThe State fun s => { s with known := s.known.insert w t }
  return t

/-- Something that is readonly can also be a literal or an array. -/
def union (a b : Ty) : Option Ty :=
  let readonly : Ty → Bool
    | .object (some s) => s == "BuiltInMixedReadonly"
    | _ => false
  let other := if readonly a then some b else if readonly b then some a else none
  other.bind fun o => match o with
    | .primitive => some (.object "BuiltInMixedReadonly")
    | .object (some s) => if s == "BuiltInArray" then some o else none
    | _ => none

mutual

partial def unify (a b : Ty) : M Unit := do
  match b with
  | .property object name p =>
    if config.refsByName && p = some (.name "current") && isRefName name then
      unify object (.object "BuiltInUseRefId")
      unify a (.object "BuiltInRefValue")
    else
      let s ← get
      if let some t := property config s.shapes (resolve s.known object) p then unify a t
  | _ =>
    if same a b then return
    match a, b with
    | .var v, _ => bind v b
    | _, .var v => bind v a
    | .function _ r c, .function _ r' c' => if c == c' then unify r r'
    | _, _ => return

partial def bind (v : Nat) (t : Ty) : M Unit := do
  if t matches .poly then return
  let known := (← get).known
  if let some u := known[v]? then return ← unify u t
  if let .var w := t then if let some u := known[w]? then return ← unify (.var v) u
  if let .phi ts := t then
    let one := (ts.map (resolve known)).foldl (init := (none : Option (Option Ty))) fun found t => match found with
      | none => some (some t)
      | some none => some none
      | some (some u) => some (if same t u then some u else union t u)
    if let some (some u) := one then return ← unify (.var v) u
  let t ← if occurs known v t then
      match ← (without v t).run with
      | some t => pure t
      | none => throw "a type is a part of itself"
    else pure t
  modify fun s => { s with known := s.known.insert v t }

end

/-! ## What the instructions say -/

variable {Op Ask : Type} (C : Context Op Ask)

def typeOf (x : Place) : Ty := .var x.id

mutual

/-- `names` are the variables of the source that were loaded. -/
partial def instr (names : TreeMap Nat String) (i : Graph.Instr Op) : M (TreeMap Nat String) := do
  let left := typeOf i.lvalue
  let is (x : Place) (t : Ty) : M Unit := unify config (typeOf x) t
  let nameOf (x : Place) : String := names.getD x.id ""
  let calls (callee : Place) (shape : Option String) (isConstructor : Bool) : M Unit := do
    let r ← fresh
    is callee (.function shape r isConstructor)
    unify config left r
  match C.look i with
  | .template _ | .jsxText | .primitive .. | .unary .. | .deleteProperty .. | .deleteElement .. | .nextPropertyOf _ => unify config left .primitive
  | .load x =>
    unify config left (typeOf x)
    return match C.name x.decl with
      | some n => names.insert i.lvalue.id n
      | none => names
  | .storeContext kind x y => if kind = .const then is x (typeOf y)
  | .store _ x y =>
    unify config left (typeOf y)
    is x (typeOf y)
  | .storeGlobal _ x | .typeCast x => unify config left (typeOf x)
  | .binary operator x y =>
    if config.typesByUse && ["+", "-", "/", "%", "*", "**", "&", "|", ">>", "<<", "^", ">", "<", ">=", "<=", "|>"].contains operator then
      is x .primitive
      is y .primitive
    unify config left .primitive
  | .update x y =>
    if config.typesByUse then is y .primitive
    is x .primitive
    unify config left .primitive
  | .updateContext x =>
    if config.typesByUse then is x .primitive
    unify config left .primitive
  | .loadGlobal b => if let some t := global config (← get) b then unify config left t
  | .call callee _ => calls callee (if config.settersByName && (nameOf callee).startsWith "set" then some "BuiltInSetState" else none) false
  | .taggedTemplate tag => calls tag none false
  | .callMethod _ m _ => calls m none false
  | .new callee _ => calls callee none true
  | .object keys _ _ hasPrototype =>
    if config.typesByUse then for k in keys do is k .primitive
    if config.typesByUse || !hasPrototype then unify config left (.object "BuiltInObject")
  | .extend o keys _ _ =>
    if config.typesByUse then for k in keys do is k .primitive
    unify config left (if config.typesByUse then .object "BuiltInObject" else typeOf o)
  | .array _ => unify config left (.object "BuiltInArray")
  | .loadProperty o n => unify config left (.property (typeOf o) (nameOf o) (some n))
  | .loadElement o _ => unify config left (.property (typeOf o) (nameOf o) none)
  | .loadForUpdate o _ k =>
    unify config left (.property (typeOf o) (nameOf o) none)
    is k .primitive
  | .advance _ collection x =>
    if collection.isNone then is x .primitive
    unify config left .primitive
  | .pattern _ _ parts x => for p in parts do
      match p with
      | .one (some n) y => is y (.property (typeOf x) (nameOf x) (some (.name n)))
      | .one none _ => pure ()
      | .rest y => if (C.look i) matches .pattern _ true _ _ then is y (.object "BuiltInArray")
  | .function g =>
    if let some g := C.function g then
      function g
      unify config left (.function "BuiltInFunction" (typeOf g.returns))
  | .objectMethod g =>
    if let some g := C.function g then function g
    unify config left .method
  | .jsx _ _ attributes .. =>
    if config.refsByName then for (n, x) in attributes do if n = some "ref" then is x (.object "BuiltInUseRefId")
    unify config left (.object "BuiltInJsx")
  | .jsxFragment .. => unify config left (.object "BuiltInJsx")
  -- what is written into `a.current` says that `a` is a ref
  | .storeProperty o n _ => unify config (← fresh) (.property (typeOf o) (nameOf o) (some n))
  | _ => pure ()
  return names

partial def function (f : Graph.Function Op Ask) : M Unit := do
  if f.kind = .component then
    match f.params with
    | p :: ps =>
      if !p.rest then unify config (typeOf p.place) (.object "BuiltInProps")
      if config.typesByUse then if let q :: _ := ps then if !q.rest then unify config (typeOf q.place) (.object "BuiltInUseRefId")
    | [] => pure ()
  let mut names : TreeMap Nat String := {}
  let mut returned := []
  for b in f.blocks do
    for φ in b.phis do unify config (typeOf φ.place) (.phi (φ.operands.map fun (_, x) => typeOf x))
    for i in b.instrs do names ← instr names i
    if let .return _ x := b.last then returned := returned ++ [typeOf x]
  match returned with
  | [] => pure ()
  | [t] => unify config (typeOf f.returns) t
  | ts => unify config (typeOf f.returns) (.phi ts)

end

end

end InferTypes

open InferTypes in
/-- Of a function and those within it. `next` is a number that no variable has. -/
def inferTypes {Op Ask : Type} (config : Config) (C : Context Op Ask) (next : Nat) (f : Graph.Function Op Ask) : Except String Types := do
  let (shapes, globals) := Shapes.tables
  let run (config : Config) : Except String (TreeMap Nat Ty) := do
    let (_, s) ← (InferTypes.function config C f).run { shapes, globals, next }
    return .ofList (s.known.keys.map fun v => (v, resolve s.known (.var v)))
  return { shapes, of := ← run config, sure := ← run { config with typesByUse := false, refsByName := false, settersByName := false } }

end ReactCompiler.Choose
