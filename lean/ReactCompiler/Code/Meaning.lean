import Facts.Below
import Facts.Step
import ReactCompiler.Code.Chains
import Facts.Memory.Inside
import ReactCompiler.Code.Steps

/-!
# What the instructions mean

`meaning S` is the `Meaning` of the instructions of JavaScript: lean-web's machine runs them. An instruction on its way is a configuration of the machine in which only the algorithms of that
instruction are active: one of `Steps`, and what it has called. A world is all there is beside them, such as the store.

Seven things are not the machine's own:

- **A function of the program** has no text here. When the machine comes to run the body of one (OrdinaryCallEvaluateBody), that is `Progress.calls`, and its graph or its tree says what
  happens. What it captured is in the function object, where the machine finds the text of other functions. `Function.prototype.toString` shows the text of a function, which the compiler
  changes, so a run that asks it for one of these stops.
- **A run stops where the facts about the machine have no proof** (`Facts.Knowledge.step`), since what stops claims nothing. It stops also when it could not go on from another configuration
  that nobody can tell from this one. No such configuration is known, and there is none when the facts say that the two do the same in both directions.
- **It stops when the stack of execution contexts is full**, since the compiler can make it less deep, and when a value says that it is *undefined* although it is an object (Annex B.3.6),
  since a question about a value is asked without the store.
- **It stops when a step looks at what belongs to a function of the program alone** (`isOwn`), such as the variables of its call. Nothing of that is here, and in the text it's something else.
  No algorithm of the standard that a built-in function or another function runs does that, as far as a program can tell that looked at all of them (spec 002 FR3).
- **A step outside of our functions doesn't see the instruction's own activations** (`goOn`), and it stops when it asks which algorithms are running and only those below could say
  (`isSettled`), and when JSON.parse would call a function.
- **It stops when something wouldn't belong to a function of the program alone any more** that did before. No algorithm gives a context or a function object another function.
- **It stops when it would give away an object that isn't there.** No step makes an address of nothing (`Facts.Memory.came`), so this is only about worlds that no program comes to.

`running` is the same without the second and the last two conditions, so that it can be computed.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory
open EcmaEngine (withAnswers)

/-- The machine that runs: a model, the standard with the algorithms of `Steps`, and the host, which must not see where the objects are. -/
structure Setting where
  M : Model
  P : Machine.Program
  /-- It takes each step of each algorithm. -/
  plain : IsPlain P
  H : HostOps M
  /-- The objects that the host keeps. -/
  [holds : Holds H.State]
  /-- `moved F σ τ`: the store `τ` has the cells of `σ`, each where `F` says, and maybe others. -/
  moved : Filling M.toSorts → M.Store → M.Store → Prop
  fills : ∀ F, Fills M F (moved F)
  /-- The same for the host's own state. -/
  hostMoved : Filling M.toSorts → H.State → H.State → Prop
  hostMoved_on : ∀ {F : Filling M.toSorts} (h : H.State), F.Pure → hostMoved F h (Holds.on F.addr h)
  blind : ∀ F, F.Pure → HostGoes H H (fun _ _ => Eq) F (moved F) fun _ _ => hostMoved F
  cells : CellLaws M
  /-- What the implementation and the host give has nothing of others in it. -/
  answers : AnswersInside M
  keeps : Reach.HostKeeps H
  /-- A store with more in it has the same cells where they were, when nothing leads out of the first one. -/
  more : ∀ {σ τ : M.Store}, (∀ r x, cellAt σ r = some x → ∀ t ∈ Holds.refs x, Has σ t) → (∀ r, Has σ r → Has τ r) → (∀ r, Has σ r → cellAt τ r = cellAt σ r) →
    ∃ F : Filling M.toSorts, F.Pure ∧ moved F σ τ ∧ ∀ r, Has σ r → F.addr r = r

attribute [instance] Setting.holds

section
variable {M : Model}

/-! ## The instruction as an algorithm and its arguments -/

/-- The name of the activation below the algorithm of an instruction. Its first local gets the result. -/
def instruction : AlgId := n%"React.Instruction"

/-- The name of the activation above it before the algorithm begins. Its locals are the arguments, and it stands at the name of the algorithm. -/
def beginning : AlgId := n%"React.Begin"

/-- How an instruction begins. -/
inductive Plan (M : Model) where
  /-- It runs an algorithm. An argument that is several values is a List that is made for it. -/
  | runs (alg : AlgId) (args : List (Value M))
  /-- It has its value at once. -/
  | gives (v : Value M)
  /-- It has no meaning yet, or these are not its operands. -/
  | stops

def text (s : Utf16) : Value M := .str (M.strLit s)

def Primitive.value : Primitive → Value M
  | .undefined => .undefined
  | .null => .null
  | .boolean b => .bool b
  | .string s => text s
  | .number .nan => .num M.numNaN
  | .number (.infinity false) => .num (M.numOf .posInf)
  | .number (.infinity true) => .num (M.numOf .negInf)
  | .number .negativeZero => .num M.numNegZero
  | .number (.rational n d) => .num (M.numOf (Prim.ratio n d))

/-- The key as the source has it. -/
def _root_.ReactCompiler.Property.value : Property → Value M
  | .name s => text (.ofString s)
  | .index i => .num (M.numOf (.int i))

/-- The same as text. -/
def _root_.ReactCompiler.Property.key : Property → Value M
  | .name s => text (.ofString s)
  | .index i => text (.ofString (toString i))

def Item.kind : Item → Value M
  | .one => .enum n%"one"
  | .spread => .enum n%"spread"
  | .hole => .enum n%"hole"

def Member.kind : Member → Value M
  | .named _ => .enum n%"named"
  | .plain _ => .enum n%"plain"
  | .computed => .enum n%"computed"
  | .method _ => .enum n%"method"
  | .computedMethod => .enum n%"computed method"
  | .spread => .enum n%"spread"

/-- The name of a member, or ~empty~. -/
def Member.name : Member → Value M
  | .named p | .plain p | .method p => p.key
  | .computed | .computedMethod | .spread => .enum n%"empty"

/-- The operators that ApplyStringOrNumericBinaryOperator knows, as it is told them. -/
def BinaryOperator.arithmetic? : BinaryOperator → Option Utf16
  | .add => some u%"+"
  | .subtract => some u%"-"
  | .multiply => some u%"*"
  | .divide => some u%"/"
  | .remainder => some u%"%"
  | .power => some u%"**"
  | .leftShift => some u%"<<"
  | .rightShift => some u%">>"
  | .rightShiftZero => some u%">>>"
  | .and => some u%"&"
  | .or => some u%"|"
  | .xor => some u%"^"
  | .less | .greater | .lessEqual | .greaterEqual | .equal | .notEqual | .same | .notSame | .in | .instanceof => none

def BinaryOperator.plan (o : BinaryOperator) (a b : Value M) : Plan M := match o.arithmetic? with
  | some s => .runs n%"React.Apply" [a, .text (M.strOfUnits s.units), b]
  | none => match o with
    | .less => .runs n%"React.Less" [a, b, .bool true]
    | .greater => .runs n%"React.Less" [b, a, .bool false]
    | .lessEqual => .runs n%"React.NotLess" [b, a, .bool false]
    | .greaterEqual => .runs n%"React.NotLess" [a, b, .bool true]
    | .equal => .runs n%"React.Equal" [a, b, .bool true]
    | .notEqual => .runs n%"React.Equal" [a, b, .bool false]
    | .same => .runs n%"React.Same" [a, b, .bool true]
    | .notSame => .runs n%"React.Same" [a, b, .bool false]
    | .in => .runs n%"React.In" [a, b]
    | .instanceof => .runs n%"React.InstanceOf" [a, b]
    | _ => .stops

def UnaryOperator.plan (o : UnaryOperator) (a : Value M) : Plan M := match o with
  | .plus => .runs n%"React.Plus" [a]
  | .minus => .runs n%"React.Minus" [a]
  | .not => .runs n%"React.Not" [a]
  | .complement => .runs n%"React.Complement" [a]
  | .typeof => .runs n%"React.Typeof" [a]
  | .numeric => .runs n%"React.Numeric" [a]
  | .void => .gives .undefined

/-- Whether the arguments of a call are its operands. -/
def isPlain (items : List Item) : Bool := items.all (· == .one)

/-- What a function object holds of a function of the program: its number, how it takes its arguments, and what it captured. -/
structure Called (M : Model) where
  fn : Fn
  count : Nat
  rest : Bool
  captured : List (Value M)

/-- It is in the place of the text, as an Abstract Closure. -/
def Called.code (c : Called M) : Value M := .closure n%"React.Function" (.math (.int (.ofNat c.fn)) :: .math (.int (.ofNat c.count)) :: .bool c.rest :: c.captured)

def called? : Value M → Option (Called M)
  | .closure a (.math (.int (.ofNat fn)) :: .math (.int (.ofNat count)) :: .bool rest :: captured) => match Nat.beq a n%"React.Function" with
    | true => some { fn, count, rest, captured }
    | false => none
  | _ => none

/-- The function of the program that a value is, if it is one. -/
def functionOf (σ : M.Store) : Value M → Option (Called M)
  | .obj f => called? (M.field σ f n%"ECMAScriptCode")
  | _ => none

def FunctionForm.constructs : FunctionForm → Bool
  | .expression => true
  | .arrow | .method => false

def FunctionShape.plan (fn : Fn) (s : FunctionShape) (isMethod : Bool) (captured : List (Value M)) : Plan M :=
  .runs n%"React.Function" [Called.code { fn, count := s.params, rest := s.rest, captured }, if isMethod then .enum n%"empty" else text s.name, .math (.int s.length),
    .enum (match s.form, s.strict with | .arrow, _ => n%"lexical" | _, true => n%"strict" | _, false => n%"global"), .bool s.strict, .bool s.form.constructs]

/-- The names and the kinds of some members. -/
def members (ms : List Member) : List (Value M) := [.rest (ms.map Member.kind), .rest (ms.map Member.name)]

/-- What the algorithm of `jsx` gets after the function and the type: the properties, and the others. -/
def props (ms : List Member) (more : Nat) (vs : List (Value M)) : List (Value M) := members ms ++ [.rest (vs.take (vs.length - more)), .rest (vs.drop (vs.length - more))]

/-- The name of the function, the type, the properties or the object that has them, and the others. -/
def jsxPlan (name : String) (type : Value M) (more : Nat) : Option (List Member) → List (Value M) → Plan M
  | some ms, vs => .runs n%"React.Jsx" (text (.ofString name) :: type :: props ms more vs)
  | none, o :: vs => .runs n%"React.JsxCall" [text (.ofString name), type, o, .rest vs]
  | none, [] => .stops

def Op.plan : Op → List (Value M) → Plan M
  | .primitive p, [] => .gives p.value
  | .jsxText t, [] => .gives (Code.text t)
  | .binary o, [a, b] => o.plan a b
  | .unary o, [a] => o.plan a
  | .typeCast, [a] => .gives a
  | .call items, f :: vs => match isPlain items with
    | true => .runs n%"React.Call" [f, .undefined, .rest vs]
    | false => .runs n%"React.CallSpread" [f, .undefined, .rest vs, .rest (items.map Item.kind)]
  | .methodCall items, o :: f :: vs => match isPlain items with
    | true => .runs n%"React.Call" [f, o, .rest vs]
    | false => .runs n%"React.CallSpread" [f, o, .rest vs, .rest (items.map Item.kind)]
  | .new items, f :: vs => match isPlain items with
    | true => .runs n%"React.New" [f, .rest vs]
    | false => .runs n%"React.NewSpread" [f, .rest vs, .rest (items.map Item.kind)]
  | .jsx via (.builtin name) ms more, vs => jsxPlan via.name (Code.text (.ofString name)) more ms vs
  | .jsx via .value ms more, tag :: vs => jsxPlan via.name tag more ms vs
  | .jsxFragment via fragment ms more, vs => .runs n%"React.JsxFragment" (Code.text (.ofString via.name) :: Code.text (.ofString fragment.name) :: props ms more vs)
  | .object ms, vs => .runs n%"React.Object" (members ms ++ [.rest vs])
  | .extend ms, o :: vs => .runs n%"React.Extend" (o :: members ms ++ [.rest vs])
  | .array items, vs => .runs n%"React.Array" [.rest (items.map Item.kind), .rest vs]
  | .regExp pattern flags, [] => .runs n%"React.RegExp" [Code.text pattern, Code.text flags]
  | .propertyLoad p, [o] => .runs n%"React.Load" [o, p.value]
  | .computedLoad, [o, key] => .runs n%"React.Load" [o, key]
  | .loadForUpdate, [o, key] => .runs n%"React.LoadForUpdate" [o, key]
  | .propertyStore p, [o, v] => .runs n%"React.Store" [o, p.value, v]
  | .computedStore, [o, key, v] => .runs n%"React.Store" [o, key, v]
  | .propertyDelete p, [o] => .runs n%"React.Delete" [o, p.value]
  | .computedDelete, [o, key] => .runs n%"React.Delete" [o, key]
  | .loadGlobal g typeof, [] => .runs n%"React.LoadGlobal" [Code.text (.ofString g.name), .bool typeof]
  | .storeGlobal name, [v] => .runs n%"React.StoreGlobal" [Code.text (.ofString name), v]
  | .function fn shape, vs => shape.plan fn false vs
  | .objectMethod fn shape, vs => shape.plan fn true vs
  | .template quasis, vs => match vs.length + 1 == quasis.length, quasis.mapM Quasi.cooked with
    | true, some texts => .runs n%"React.Template" [.rest (texts.map Code.text), .rest vs]
    | _, _ => .stops
  | .toText, [a] => .runs n%"React.ToText" [a]
  | .toKey, [a] => .runs n%"React.ToKey" [a]
  | .getIterator, [a] => .runs n%"React.GetIterator" [a]
  | .iteratorNext, [a] => .runs n%"React.IteratorNext" [a]
  | .iteratorClose, [a] => .runs n%"React.IteratorClose" [a]
  | .getProperties, [a] => .runs n%"React.GetProperties" [a]
  | .nextPropertyOf, [a] => .runs n%"React.IteratorNext" [a]
  | .update isPrefix increments, [a] => .runs n%"React.Update" [a, .bool isPrefix, .bool increments]
  | .declareContext hoisted, [] => .runs n%"React.DeclareContext" [.bool hoisted]
  | .loadContext, [env] => .runs n%"React.LoadContext" [env]
  | .storeContext declares, [env, v] => .runs n%"React.StoreContext" [env, v, .bool declares]
  | .updateContext isPrefix increments, [env] => .runs n%"React.UpdateContext" [env, .bool isPrefix, .bool increments]
  | .destructure (.array items), [v] => .runs n%"React.ArrayPattern" [v, .rest (items.map Item.kind)]
  | .destructure (.object names rest), [v] => .runs n%"React.ObjectPattern" [v, .rest (names.map Property.key), .bool rest]
  | .startMemoize _, _ | .finishMemoize _, [] => .gives .undefined
  -- No meaning yet.
  | .metaProperty _ _, _ | .taggedTemplate _, _ | .await, _ | .debugger, _ | .unsupported _, _ => .stops
  -- Not the operands that the instruction has.
  | .primitive _, _ | .jsxText _, _ | .binary _, _ | .unary _, _ | .typeCast, _ | .call _, _ | .methodCall _, _ | .new _, _ | .jsx _ _ _ _, _ | .regExp _ _, _
  | .propertyLoad _, _ | .computedLoad, _ | .loadForUpdate, _ | .propertyStore _, _ | .computedStore, _ | .propertyDelete _, _ | .computedDelete, _ | .loadGlobal _ _, _ | .storeGlobal _, _ | .toText, _
  | .toKey, _ | .getIterator, _ | .iteratorNext, _ | .iteratorClose, _ | .getProperties, _ | .nextPropertyOf, _ | .update _ _, _ | .declareContext _, _ | .loadContext, _
  | .storeContext _, _ | .updateContext _ _, _ | .destructure _, _ | .finishMemoize _, _ | .extend _, _ => .stops

/-! ## How it begins -/

/-- A new List. -/
def listed (vs : List (Value M)) (σ : M.Store) : Value M × M.Store :=
  (.list (M.alloc σ n%"List" []).1, M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs)

/-- The arguments, with a List for each that is several values. -/
def made : List (Value M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | .rest vs :: as, σ => ((listed vs σ).1 :: (made as (listed vs σ).2).1, (made as (listed vs σ).2).2)
  | v :: as, σ => (v :: (made as σ).1, (made as σ).2)

def isRequired : Notation.ParamMode → Bool
  | .required => true
  | .optional | .rest => false

/-- The activation of an algorithm whose result goes to the local `d` below it. All parameters of the algorithms in `Steps` have to be given. -/
def activation (P : Machine.Program) (alg : AlgId) (args : List (Value M)) (d : Nat) : Option (Frame M.toSorts) := match P.def? alg with
  | some (.proc q) => match q.params.all isRequired && Nat.beq q.params.length args.length with
    | true => some (.alg q.id 0 (initialLocals args q.size) d)
    | false => none
  | _ => none

variable {H : HostOps M}

/-- The activations that an instruction begins with. Nothing in the world changes yet. -/
def Plan.frames : Plan M → List (Frame M.toSorts)
  | .gives v => [.alg instruction 0 #[v] 0]
  | .runs alg args => [.alg beginning alg ⟨args⟩ 0, .alg instruction 0 #[.absent] 0]
  | .stops => []

/-! ## How it goes on -/

/-- An instruction that writes several variables ends with a List. The value that stands for them has them in itself. -/
def together (σ : M.Store) : Value M → Value M
  | .list r => .rest (M.elems σ r)
  | v => v

/-- Whether an object says that it is *undefined* (Annex B.3.6). -/
def isOdd (σ : M.Store) : Value M → Bool
  | .obj r => isThere (M.field σ r n%"IsHTMLDDA")
  | _ => false

/-- The result of an instruction, from the Completion Record of its algorithm. -/
def result (σ : M.Store) (v : Value M) : Option (End (Value M)) :=
  let value (v : Value M) : Option (End (Value M)) := if isOdd σ v || (match v with | .rest vs => vs.any (isOdd σ) | _ => false) then none else some (.value v)
  match v with
  | .completion t v _ => match Nat.beq t n%"throw" with
    | true => if isOdd σ v then none else some (.thrown v)
    | false => value (together σ v)
  | v => value (together σ v)

abbrev Comes (M : Model) (H : HostOps M) := Progress (Config M H) (Value M) (World M H) H.Choice Fn

/-- A step of the machine. -/
def ofStep : StepResult M H → Comes M H
  | .next c => .next c
  | .needs _ k => .needs k
  | .done v c => .ends (.value v) (world c)
  | .stop _ _ => .stops

/-! ## What nobody else may look at

The machine makes an execution context and an Environment Record for a call of a function of the program, as for every function. What is in some of their fields is the function's own business:
the text has its variables there, and a graph has nothing. So no step may look at these, nor at those of the function object that say what its code is. -/

/-- Whether a value is a function of the program. -/
def isOurs (σ : M.Store) (v : Value M) : Bool := (functionOf σ v).isSome

/-- Whether a cell is a function of the program, or the execution context or the Environment Record of a call of one. -/
def isOwn (σ : M.Store) (r : Ref) : Bool := isOurs σ (.obj r) || isOurs σ (M.field σ r n%"Function") || isOurs σ (M.field σ r n%"FunctionObject")

/-- What is known where these cells keep to themselves what they have. -/
def keeping (σ : M.Store) : Knowledge M.toSorts := { Knowledge.nothing with secret := some (isOwn σ) }

/-- What is different at a place from what the machine does by itself. -/
inductive Spot where
  | begins
  | ended
  /-- Before the body of a function. -/
  | entering
  /-- At the body of a function of the program. -/
  | body
  /-- Where somebody wants the text of a function. -/
  | text
  /-- A step that looks at what is the function's own where that makes no difference. Before the body its environment goes into the Environment Record of the call, that gets the *this* value, and
  `new` keeps it for later. When the function is made, MakeConstructor asks whether it has any code. -/
  | prepares
  | other
deriving DecidableEq

def spot (alg : AlgId) (pc : Nat) : Spot := match Nat.beq alg beginning, Nat.beq alg instruction, Nat.beq pc 0 with
  | true, _, _ => .begins
  | false, true, _ => .ended
  | false, false, false => match Nat.beq alg n%"NewFunctionEnvironment" && Nat.beq pc 7 || Nat.beq alg n%"OrdinaryCallBindThis" && Nat.beq pc 4 ||
      Nat.beq alg n%"ECMAScript function object.[[Construct]]" && Nat.beq pc 15 with
    | true => .prepares
    | false => .other
  | false, false, true => match Nat.beq alg n%"OrdinaryCallEvaluateBody", Nat.beq alg n%"React.Body", Nat.beq alg n%"%Function.prototype.toString%" with
    | true, _, _ => .entering
    | false, true, _ => .body
    | false, false, true => .text
    | false, false, false => match Nat.beq alg n%"MakeConstructor" with
      | true => .prepares
      | false => .other

/-! ## What only those below could say

Some steps ask which algorithms are running: whether this array is being joined already, say. Here only those outside are there, and in a run of the text there are others below. -/

/-- Whether the innermost call of SortIndexedProperties is one of these, and its caller, too. -/
def hasSort : List (Frame M.toSorts) → Bool
  | .alg a _ _ _ :: .alg b pc L d :: fs => Nat.beq a n%"SortIndexedProperties" || hasSort (.alg b pc L d :: fs)
  | _ :: fs => hasSort fs
  | [] => false

/-- Whether the activations outside settle a question, so that it has the same answer whatever is below them, when that is calm. -/
def settles (fs : List (Frame M.toSorts)) : Asked → Bool
  | .node | .json | .operator | .strictEval | .directEval => true
  | .sorted | .copied => hasSort fs
  | .joined | .caught | .garbage => false

/-- Whether nobody in there is in JSON.parse, and the closest two are neither the operator of a script nor a direct `eval`. -/
def isCalm (below : List (Frame M.toSorts)) : Bool :=
  !isRunning n%"ParseJSON" below && noneOf [n%"ApplyStringOrNumericBinaryOperator", n%"PerformEval"] (below.take 2)

def questions : List Asked := [.node, .operator, .strictEval, .directEval, .json, .joined, .sorted, .copied, .caught, .garbage]

/-- Whether that's so for all that the next step asks. -/
def isSettled (P : Machine.Program) (c : Config M H) : Bool := questions.all fun q => !nextAsks P c q || settles (c.frames.drop 1) q

/-- Whether there is no room for one more execution context. -/
def isFull (c : Config M H) : Bool := Nat.ble M.limits.callDepth (Act.contextDepth c.store c.context)

/-! ## Inside and outside -/

/-- The algorithms that take an instruction apart. All others are outside of our functions, and a text runs them, too. -/
def insides : Std.HashSet AlgId := .ofList (Steps.all.map (·.id))

def isOutside : Frame M.toSorts → Bool
  | .alg a _ _ _ => !insides.contains a
  | .resumed _ _ => true

/-- The activations outside that run now, and those that wait below them: the instruction's own. -/
def outer (c : Config M H) : Config M H := { c with frames := c.frames.takeWhile isOutside }
def inner (c : Config M H) : List (Frame M.toSorts) := c.frames.dropWhile isOutside

/-- One step of the machine, as it is. -/
def machine (P : Machine.Program) (c : Config M H) : Comes M H := match isFull c with
  | true => .stops
  | false => ofStep (Knowledge.nothing.step P H c)

/-- A step with other activations below. When the ones above are done, their value goes to the local `to` of these. -/
def onTop (below : List (Frame M.toSorts)) (to : Nat) : StepResult M H → Comes M H
  | .next d => .next (d.over below)
  | .needs _ k => .needs fun x => (k x).map (·.over below)
  | .done v d => ofStep (returnValue to below d.context d.agent d.host d.steps v d.store)
  | .stop _ _ => .stops

/-- One step outside, where nothing else is known than `K`. What waits below isn't there for it. -/
def goOn (K : Knowledge M.toSorts) (P : Machine.Program) (c : Config M H) : Comes M H := match isFull c || !isSettled P (outer c) || !isCalm (inner c) with
  | true => .stops
  | false => onTop (inner c) (returnsTo (outer c).frames 0) (K.step P H (outer c))

/-- One step. -/
def go (P : Machine.Program) (c : Config M H) : Comes M H := match c.frames with
  | .alg alg pc L d :: below => match spot alg pc with
    | .begins => match activation P pc (made L.toList c.store).1 d with
      | some f => .next { c with frames := f :: below, store := (made L.toList c.store).2 }
      | none => .stops
    | .ended => match result c.store (local? L 0) with
      | some e => .ends e (world c)
      | none => .stops
    | .entering => match functionOf c.store (local? L 0) with
      | some f => match activation P n%"React.EvaluateBody" [local? L 0, local? L 1, .math (.int (.ofNat f.count)), .bool f.rest] d with
        | some frame => .next { c with frames := frame :: below }
        | none => .stops
      | none => goOn (keeping c.store) P c
    | .body => match functionOf c.store (local? L 0), local? L 1 with
      | some f, .list l => match (f.captured ++ M.elems c.store l).any (isOdd c.store) || isRunning n%"ParseJSON" c.frames with
        | true => .stops
        | false => .calls f.fn (f.captured ++ M.elems c.store l) (world c)
      | _, _ => .stops
    | .text => match functionOf c.store (local? L 0) with
      | some _ => .stops
      | none => goOn (keeping c.store) P c
    | .prepares => machine P c
    | .other => match insides.contains alg with
      | true => machine P c
      | false => goOn (keeping c.store) P c
  | _ => machine P c

/-- How a function of the program returns to the algorithm that called it. -/
def completion : End (Value M) → Value M
  | .value v => .completion n%"return" v (.enum n%"empty")
  | .thrown v => .completion n%"throw" v (.enum n%"empty")

/-- The activations of an instruction that waited, when the function that it called has ended. -/
def comeBack (e : End (Value M)) : List (Frame M.toSorts) → List (Frame M.toSorts)
  | .alg _ _ _ d :: below => (deliver below d (completion e)).getD []
  | _ => []

/-! ## Questions -/

/-- ToBoolean (§7.1.2). -/
def isTrue : Value M → Bool
  | .undefined | .null => false
  | .bool b => b
  | .num x => !(isZero x || M.numIs x M.numNaN)
  | .big n => !(M.bigInt n == 0)
  | .str s => !(M.strLength s == 0)
  | _ => true

def Ask.answer : Ask → List (Value M) → Bool
  | .always, _ => true
  | .truth, [v] => isTrue v
  | .falsehood, [v] => !isTrue v
  | .present, [v] => match v with | .undefined | .null => false | _ => true
  | .same, [v, w] => compared .strict v w
  | _, _ => false

/-- The single values of an instruction that writes several variables. -/
def parts : Value M → List (Value M)
  | .rest vs => vs
  | v => [v]

end

/-! ## The meaning -/

/-- The meaning of the instructions as a program that runs. -/
def running (M : Model) (P : Machine.Program) (H : HostOps M) : Meaning where
  Op := Op
  Value := Value M
  World := World M H
  Going := Config M H
  Choice := H.Choice
  Fn := Fn
  Ask := Ask
  answer := Ask.answer
  undefined := .undefined
  parts := parts
  start op vs w := w.running (op.plan vs).frames
  step := go P
  back g e w := w.running (comeBack e g.frames)

namespace Setting

variable (S : Setting)

/-- Two worlds with the objects elsewhere. -/
structure Shifted (F : Filling S.M.toSorts) (u w : World S.M S.H) : Prop where
  context : w.context = u.context.map F.addr
  agent : w.agent = F.addr u.agent
  store : S.moved F u.store w.store
  host : S.hostMoved F u.host w.host

/-- Two configurations with the objects elsewhere. -/
def Moved (F : Filling S.M.toSorts) (c d : Config S.M S.H) : Prop := Under F (S.moved F) (fun _ _ => S.hostMoved F) c d

/-- All the objects that an instruction gives to a function, keeps for when that has ended, or ends with, are there. And what belongs to a function of the program alone still does after
a step. -/
def AreThere (c : Config S.M S.H) : Comes S.M S.H → Prop
  | .next d => ∀ r, isOwn c.store r = true → isOwn d.store r = true
  | .needs k => ∀ x d, k x = some d → ∀ r, isOwn c.store r = true → isOwn d.store r = true
  | .calls _ vs w => (∀ r ∈ Holds.refs vs, Has w.store r) ∧ ∀ r ∈ Holds.refs c.frames, Has w.store r
  | .ends e w => match e with | .value v | .thrown v => ∀ r ∈ v.refs, Has w.store r
  | .stops => True

/-- No configuration that nobody can tell from this one stops, or gives away an object that isn't there. -/
def GoesOn (c : Config S.M S.H) : Prop := ∀ m d, Chain S.Moved m c d → go S.P d ≠ .stops ∧ S.AreThere d (go S.P d)

open Classical in
/-- spec 001 FR9: the meaning of the instructions of JavaScript. -/
noncomputable def meaning : Meaning := { running S.M S.P S.H with step := fun c => if S.GoesOn c then go S.P c else .stops }

end Setting

end ReactCompiler.Code
