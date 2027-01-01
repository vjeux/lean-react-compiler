import Facts.Step
import ReactCompiler.Code.Steps

/-!
# What the instructions mean

`meaning S` is the `Meaning` of the instructions of JavaScript: lean-web's machine runs them. A world is a configuration of the machine whose activations all wait, and an instruction on
its way is one that has an algorithm of `Steps` above them.

Three things are not the machine's own:

- **A function of the program** has no text here. When the machine comes to run the body of one (OrdinaryCallEvaluateBody), that is `Progress.calls`, and its graph or its tree says what
  happens. What it captured is in the function object, where the machine finds the text of other functions. `Function.prototype.toString` shows the text of a function, which the compiler
  changes, so a run that asks it for one of these stops.
- **A run stops where the facts about the machine have no proof** (`Facts.Knowledge.step`), since what stops claims nothing. It stops also when it could not go on from another configuration
  that nobody can tell from this one. No such configuration is known, and there is none when the facts say that the two do the same in both directions.
- **It stops when the stack of execution contexts is full**, since the compiler can make it less deep, and when a value says that it is *undefined* although it is an object (Annex B.3.6),
  since a question about a value is asked without the store.

`running` is the same without the second condition, so that it can be computed.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts
open EcmaEngine (withAnswers)

/-- The machine that runs: a model, the standard with the algorithms of `Steps`, and the host, which must not see where the objects are. -/
structure Setting where
  M : Model
  P : Machine.Program
  H : HostOps M
  /-- `moved F σ τ`: the store `τ` has the cells of `σ`, each where `F` says, and maybe others. -/
  moved : Filling M.toSorts → M.Store → M.Store → Prop
  fills : ∀ F, Fills M F (moved F)
  /-- The same for the host's own state. -/
  hostMoved : Filling M.toSorts → H.State → H.State → Prop
  blind : ∀ F, F.Pure → HostGoes H H (fun _ _ => Eq) F (moved F) fun _ _ => hostMoved F

section
variable {M : Model}

/-! ## The instruction as an algorithm and its arguments -/

/-- The name of the activation below the algorithm of an instruction. Its first local gets the result. -/
def instruction : AlgId := n%"React.Instruction"

/-- An argument of an algorithm: a value, or a List that is made for it. -/
inductive Arg (M : Model) where
  | one (v : Value M)
  | list (vs : List (Value M))

/-- How an instruction begins. -/
inductive Plan (M : Model) where
  | runs (alg : AlgId) (args : List (Arg M))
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
  | some s => .runs n%"React.Apply" [.one a, .one (.text (M.strOfUnits s.units)), .one b]
  | none => match o with
    | .less => .runs n%"React.Less" [.one a, .one b, .one (.bool true)]
    | .greater => .runs n%"React.Less" [.one b, .one a, .one (.bool false)]
    | .lessEqual => .runs n%"React.NotLess" [.one b, .one a, .one (.bool false)]
    | .greaterEqual => .runs n%"React.NotLess" [.one a, .one b, .one (.bool true)]
    | .equal => .runs n%"React.Equal" [.one a, .one b, .one (.bool true)]
    | .notEqual => .runs n%"React.Equal" [.one a, .one b, .one (.bool false)]
    | .same => .runs n%"React.Same" [.one a, .one b, .one (.bool true)]
    | .notSame => .runs n%"React.Same" [.one a, .one b, .one (.bool false)]
    | .in => .runs n%"React.In" [.one a, .one b]
    | .instanceof => .runs n%"React.InstanceOf" [.one a, .one b]
    | _ => .stops

def UnaryOperator.plan (o : UnaryOperator) (a : Value M) : Plan M := match o with
  | .plus => .runs n%"React.Plus" [.one a]
  | .minus => .runs n%"React.Minus" [.one a]
  | .not => .runs n%"React.Not" [.one a]
  | .complement => .runs n%"React.Complement" [.one a]
  | .typeof => .runs n%"React.Typeof" [.one a]
  | .numeric => .runs n%"React.Numeric" [.one a]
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
  | .expression | .declaration => true
  | .arrow | .method => false

def FunctionShape.plan (fn : Fn) (s : FunctionShape) (isMethod : Bool) (captured : List (Value M)) : Plan M :=
  .runs n%"React.Function" [.one (Called.code { fn, count := s.params, rest := s.rest, captured }), .one (if isMethod then .enum n%"empty" else text s.name), .one (.math (.int s.length)),
    .one (.enum (match s.form, s.strict with | .arrow, _ => n%"lexical" | _, true => n%"strict" | _, false => n%"global")), .one (.bool s.strict), .one (.bool s.form.constructs)]

/-- The names and the kinds of some members. -/
def members (ms : List Member) : List (Arg M) := [.list (ms.map Member.kind), .list (ms.map Member.name)]

/-- What the algorithm of `jsx` gets after the function and the type: the properties, and the key. -/
def props (ms : List Member) (key : Bool) (vs : List (Value M)) : List (Arg M) := match key with
  | true => members ms ++ [.list vs.dropLast, .list (vs.drop (vs.length - 1))]
  | false => members ms ++ [.list vs, .list []]

/-- The type, the properties or the object that has them, and the key. -/
def jsxPlan (f type : Value M) : Option (List Member) → Bool → List (Value M) → Plan M
  | some ms, key, vs => .runs n%"React.Jsx" (.one f :: .one type :: props ms key vs)
  | none, false, [o] => .runs n%"React.JsxCall" [.one f, .one type, .one o, .list []]
  | none, true, [o, k] => .runs n%"React.JsxCall" [.one f, .one type, .one o, .list [k]]
  | none, _, _ => .stops

def Op.plan : Op → List (Value M) → Plan M
  | .primitive p, [] => .gives p.value
  | .jsxText t, [] => .gives (Code.text t)
  | .binary o, [a, b] => o.plan a b
  | .unary o, [a] => o.plan a
  | .typeCast, [a] => .gives a
  | .call items, f :: vs => match isPlain items with
    | true => .runs n%"React.Call" [.one f, .one .undefined, .list vs]
    | false => .runs n%"React.CallSpread" [.one f, .one .undefined, .list vs, .list (items.map Item.kind)]
  | .methodCall items, o :: f :: vs => match isPlain items with
    | true => .runs n%"React.Call" [.one f, .one o, .list vs]
    | false => .runs n%"React.CallSpread" [.one f, .one o, .list vs, .list (items.map Item.kind)]
  | .new items, f :: vs => match isPlain items with
    | true => .runs n%"React.New" [.one f, .list vs]
    | false => .runs n%"React.NewSpread" [.one f, .list vs, .list (items.map Item.kind)]
  | .jsx (.builtin name) ms key, f :: vs => jsxPlan f (Code.text (.ofString name)) ms key vs
  | .jsx .value ms key, f :: tag :: vs => jsxPlan f tag ms key vs
  | .jsxFragment ms key, f :: tag :: vs => jsxPlan f tag (some ms) key vs
  | .object ms, vs => .runs n%"React.Object" (members ms ++ [.list vs])
  | .extend ms, o :: vs => .runs n%"React.Extend" (.one o :: members ms ++ [.list vs])
  | .array items, vs => .runs n%"React.Array" [.list (items.map Item.kind), .list vs]
  | .regExp pattern flags, [] => .runs n%"React.RegExp" [.one (Code.text pattern), .one (Code.text flags)]
  | .propertyLoad p, [o] => .runs n%"React.Load" [.one o, .one p.value]
  | .computedLoad, [o, key] => .runs n%"React.Load" [.one o, .one key]
  | .propertyStore p, [o, v] => .runs n%"React.Store" [.one o, .one p.value, .one v]
  | .computedStore, [o, key, v] => .runs n%"React.Store" [.one o, .one key, .one v]
  | .propertyDelete p, [o] => .runs n%"React.Delete" [.one o, .one p.value]
  | .computedDelete, [o, key] => .runs n%"React.Delete" [.one o, .one key]
  | .loadGlobal g typeof, [] => .runs n%"React.LoadGlobal" [.one (Code.text (.ofString g.name)), .one (.bool typeof)]
  | .storeGlobal name, [v] => .runs n%"React.StoreGlobal" [.one (Code.text (.ofString name)), .one v]
  | .function fn shape, vs => shape.plan fn false vs
  | .objectMethod fn shape, vs => shape.plan fn true vs
  | .template quasis, vs => match vs.length + 1 == quasis.length, quasis.mapM Quasi.cooked with
    | true, some texts => .runs n%"React.Template" [.list (texts.map Code.text), .list vs]
    | _, _ => .stops
  | .toText, [a] => .runs n%"React.ToText" [.one a]
  | .toKey, [a] => .runs n%"React.ToKey" [.one a]
  | .getIterator, [a] => .runs n%"React.GetIterator" [.one a]
  | .iteratorNext, [a] => .runs n%"React.IteratorNext" [.one a]
  | .iteratorClose, [a] => .runs n%"React.IteratorClose" [.one a]
  | .getProperties, [a] => .runs n%"React.GetProperties" [.one a]
  | .nextPropertyOf, [a] => .runs n%"React.IteratorNext" [.one a]
  | .update isPrefix increments, [a] => .runs n%"React.Update" [.one a, .one (.bool isPrefix), .one (.bool increments)]
  | .declareContext hoisted, [] => .runs n%"React.DeclareContext" [.one (.bool hoisted)]
  | .loadContext, [env] => .runs n%"React.LoadContext" [.one env]
  | .storeContext declares, [env, v] => .runs n%"React.StoreContext" [.one env, .one v, .one (.bool declares)]
  | .updateContext isPrefix increments, [env] => .runs n%"React.UpdateContext" [.one env, .one (.bool isPrefix), .one (.bool increments)]
  | .destructure (.array items), [v] => .runs n%"React.ArrayPattern" [.one v, .list (items.map Item.kind)]
  | .destructure (.object names rest), [v] => .runs n%"React.ObjectPattern" [.one v, .list (names.map Property.key), .one (.bool rest)]
  | .startMemoize _ _, _ => .gives .undefined
  | .finishMemoize _, [_] => .gives .undefined
  -- No meaning yet.
  | .metaProperty _ _, _ | .taggedTemplate _, _ | .await, _ | .debugger, _ | .unsupported _, _ => .stops
  -- Not the operands that the instruction has.
  | .primitive _, _ | .jsxText _, _ | .binary _, _ | .unary _, _ | .typeCast, _ | .call _, _ | .methodCall _, _ | .new _, _ | .jsx _ _ _, _ | .jsxFragment _ _, _ | .regExp _ _, _
  | .propertyLoad _, _ | .computedLoad, _ | .propertyStore _, _ | .computedStore, _ | .propertyDelete _, _ | .computedDelete, _ | .loadGlobal _ _, _ | .storeGlobal _, _ | .toText, _
  | .toKey, _ | .getIterator, _ | .iteratorNext, _ | .iteratorClose, _ | .getProperties, _ | .nextPropertyOf, _ | .update _ _, _ | .declareContext _, _ | .loadContext, _
  | .storeContext _, _ | .updateContext _ _, _ | .destructure _, _ | .finishMemoize _, _ | .extend _, _ => .stops

/-! ## How it begins -/

/-- A new List. -/
def listed (vs : List (Value M)) (σ : M.Store) : Value M × M.Store :=
  (.list (M.alloc σ n%"List" []).1, M.setElems (M.alloc σ n%"List" []).2 (M.alloc σ n%"List" []).1 vs)

/-- The arguments, with the Lists that they need. -/
def made : List (Arg M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | .one v :: as, σ => (v :: (made as σ).1, (made as σ).2)
  | .list vs :: as, σ => ((listed vs σ).1 :: (made as (listed vs σ).2).1, (made as (listed vs σ).2).2)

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

/-- A configuration that can't go on. -/
def halted (c : Config M H) : Config M H := { c with frames := [] }

def Plan.start (P : Machine.Program) (w : Config M H) : Plan M → Config M H
  | .gives v => { w with frames := .alg instruction 0 #[v] 0 :: w.frames }
  | .runs alg args => match activation P alg (made args w.store).1 0 with
    | some f => { w with frames := f :: .alg instruction 0 #[.absent] 0 :: w.frames, store := (made args w.store).2 }
    | none => halted w
  | .stops => halted w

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

abbrev Comes (M : Model) (H : HostOps M) := Progress (Config M H) (Value M) (Config M H) H.Choice Fn

/-- A step of the machine. -/
def ofStep : StepResult M H → Comes M H
  | .next c => .next c
  | .needs _ k => .needs k
  | .done v c => .ends (.value v) c
  | .stop _ _ => .stops

/-- What is different at a place from what the machine does by itself. -/
inductive Spot where
  | ended
  /-- Before the body of a function. -/
  | entering
  /-- At the body of a function of the program. -/
  | body
  /-- Where somebody wants the text of a function. -/
  | text
  | other
deriving DecidableEq

def spot (alg : AlgId) (pc : Nat) : Spot := match Nat.beq alg instruction, Nat.beq pc 0 with
  | true, _ => .ended
  | false, false => .other
  | false, true => match Nat.beq alg n%"OrdinaryCallEvaluateBody", Nat.beq alg n%"React.Body", Nat.beq alg n%"%Function.prototype.toString%" with
    | true, _, _ => .entering
    | false, true, _ => .body
    | false, false, true => .text
    | false, false, false => .other

/-- Whether there is no room for one more execution context. -/
def isFull (c : Config M H) : Bool := Nat.ble M.limits.callDepth (Act.contextDepth c.store c.context)

/-- One step of an instruction, where nothing else is known. -/
def goOn (P : Machine.Program) (c : Config M H) : Comes M H := match isFull c with
  | true => .stops
  | false => ofStep (Knowledge.nothing.step P H c)

/-- One step. -/
def go (P : Machine.Program) (c : Config M H) : Comes M H := match c.frames with
  | .alg alg pc L d :: below => match spot alg pc with
    | .ended => match result c.store (local? L 0) with
      | some e => .ends e { c with frames := below }
      | none => .stops
    | .entering => match functionOf c.store (local? L 0) with
      | some f => match activation P n%"React.EvaluateBody" [local? L 0, local? L 1, .math (.int (.ofNat f.count)), .bool f.rest] d with
        | some frame => .next { c with frames := frame :: below }
        | none => .stops
      | none => goOn P c
    | .body => match functionOf c.store (local? L 0), local? L 1 with
      | some f, .list l => match (f.captured ++ M.elems c.store l).any (isOdd c.store) with
        | true => .stops
        | false => .calls f.fn (f.captured ++ M.elems c.store l) c
      | _, _ => .stops
    | .text => match functionOf c.store (local? L 0) with
      | some _ => .stops
      | none => goOn P c
    | .other => goOn P c
  | _ => goOn P c

/-- How a function of the program returns to the algorithm that called it. -/
def completion : End (Value M) → Value M
  | .value v => .completion n%"return" v (.enum n%"empty")
  | .thrown v => .completion n%"throw" v (.enum n%"empty")

def comeBack (e : End (Value M)) (w : Config M H) : Config M H := match w.frames with
  | .alg _ _ _ d :: below => match deliver below d (completion e) with
    | some frames => { w with frames }
    | none => halted w
  | _ => halted w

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
  World := Config M H
  Going := Config M H
  Choice := H.Choice
  Fn := Fn
  Ask := Ask
  answer := Ask.answer
  undefined := .undefined
  parts := parts
  start op vs w := (op.plan vs).start P w
  step := go P
  back _ e w := comeBack e w

/-- All the objects of something are elsewhere. One of the two things has them where the other one says, and maybe more in its store. -/
structure Link (M : Model) where
  to : Filling M.toSorts
  pure : to.Pure
  /-- Whether `to` leads from the first one to the second one, or the other way round. -/
  isForward : Bool

/-- `R F a b` says that `b` is `a` with its objects where `F` says. -/
def Link.Joins {M : Model} {α : Type} (R : Filling M.toSorts → α → α → Prop) (l : Link M) (a b : α) : Prop := match l.isForward with
  | true => R l.to a b
  | false => R l.to b a

/-- From one thing to another one that nobody can tell from it, in some steps. -/
def Chain {M : Model} {α : Type} (R : Filling M.toSorts → α → α → Prop) : List (Link M) → α → α → Prop
  | [], a, b => a = b
  | l :: ls, a, c => ∃ b, l.Joins R a b ∧ Chain R ls b c

namespace Setting

variable (S : Setting)

/-- Two configurations with the objects elsewhere. -/
def Moved (F : Filling S.M.toSorts) (c d : Config S.M S.H) : Prop := Under F (S.moved F) (fun _ _ => S.hostMoved F) c d

/-- No configuration that nobody can tell from this one stops. -/
def GoesOn (c : Config S.M S.H) : Prop := ∀ m d, Chain S.Moved m c d → go S.P d ≠ .stops

open Classical in
/-- spec 001 FR9: the meaning of the instructions of JavaScript. -/
noncomputable def meaning : Meaning := { running S.M S.P S.H with step := fun c => if S.GoesOn c then go S.P c else .stops }

end Setting

end ReactCompiler.Code
