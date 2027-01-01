import Ecma.Lower.Table
import Ecma.Notation.Program
import ReactCompiler.Code.Instruction

/-!
# What the instructions do, as algorithms of the standard

Each algorithm here is written like those of ECMA-262, as data, and lean-web's machine runs it. It does what the evaluation of the expression does that the instruction comes from, once the
values of the operands are known: for `a.b` the standard makes a Reference Record and calls GetValue, and so does `Load`.

Where an instruction has operands in several ways, such as `f(a, ...b)`, the algorithm gets them as a List, and another one that says how each is meant.
-/

namespace ReactCompiler.Code.Steps

open Ecma Ecma.Notation

/-! ## Writing them down -/

/-- A step without its number. -/
abbrev Line := StepPath → Step

/-- Some steps within step `p`. -/
def within (p : StepPath) (lines : List Line) : List Step := lines.zipIdx.map fun (l, i) => l (p * 256 + i + 1)

/-- An algorithm, which ends with a Completion Record. -/
def algorithm (id : Name) (params : List Name) (lines : List Line) : Alg :=
  { id, clause := n%"react-compiler", params := params.map fun x => { name := x }, completion := true, body := .steps (within 0 lines) }

section
variable (x : Name) (e : Expr) (c : Cond) (yes no lines : List Line)

def lets : Line := fun p => .let_ p x e
def sets (target e : Expr) : Line := fun p => .set p target e
def perform : Line := fun p => .perform p e
def returns : Line := fun p => .return_ p e
def throws : Line := fun p => .throw_ p x
def when (no : List Line := []) : Line := fun p => .if_ p c (within p yes) (within p no)
def loop : Line := fun p => .while_ p c (within p lines)
def append (e list : Expr) : Line := fun p => .act p .append [e, list]

end

def call (alg : Name) (args : List Expr) : Expr := .call alg args
/-- `? Alg(…)` -/
def try_ (alg : Name) (args : List Expr) : Expr := .returnIfAbrupt (.call alg args)
/-- `! Alg(…)` -/
def must (alg : Name) (args : List Expr) : Expr := .mustBeNormal (.call alg args)
def enum (x : Name) : Expr := .lit (.enum x)
def int (n : Int) : Expr := .lit (.math n 1)
def bool (b : Bool) : Expr := .lit (.bool b)
def undefined : Expr := .lit .undefined
/-- `x is ~e~` -/
def isEnum (x e : Name) : Cond := .is (.var x) (enum e)
def isTrue (e : Expr) : Cond := .is e (bool true)
def isFalse (e : Expr) : Cond := .is e (bool false)
/-- `i < the number of elements in xs` -/
def isIndex (i xs : Name) : Cond := .compare .lt (.var i) (.prim .listLength [.var xs])
/-- `Set i to i + 1` -/
def advance (i : Name) : Line := sets (.var i) (.prim .add [.var i, int 1])
/-- `xs[i]` -/
def at_ (xs i : Name) : Expr := .index (.var xs) (.var i)
/-- `! ToString(𝔽(n))` -/
def indexKey (n : Name) : Expr := must n%"ToString" [.prim .toNumber [.var n]]

/-! ## What the function around the instruction is -/

/-- The function object that is running. -/
def active (slot : Name) : Expr := .field (.prim .activeFunction []) slot

/-- The Reference Record that the evaluation of `object.key` and `object[key]` ends with. -/
def reference (object key : Expr) : Expr :=
  .record n%"Reference Record" [n%"Base", n%"ReferencedName", n%"Strict", n%"ThisValue"] [object, key, active n%"Strict", enum n%"empty"]

/-- Where the variables are that are declared outside of all functions: in the module, or in the realm for a script. -/
def outside : Alg := algorithm n%"React.Outside" [] [
  lets n%"module" (active n%"ScriptOrModule"),
  when (.isA (.var n%"module") (.record n%"Source Text Module Record")) [returns (.field (.var n%"module") n%"Environment")],
  lets n%"realm" (active n%"Realm"),
  returns (.field (.var n%"realm") n%"GlobalEnv")]

/-! ## Properties -/

def load : Alg := algorithm n%"React.Load" [n%"object", n%"key"] [
  lets n%"ref" (reference (.var n%"object") (.var n%"key")),
  returns (try_ n%"GetValue" [.var n%"ref"])]

/-- GetValue writes the key into the Reference Record, and PutValue takes it from there. -/
def loadForUpdate : Alg := algorithm n%"React.LoadForUpdate" [n%"object", n%"key"] [
  lets n%"ref" (reference (.var n%"object") (.var n%"key")),
  lets n%"value" (try_ n%"GetValue" [.var n%"ref"]),
  returns (.list [.var n%"value", .field (.var n%"ref") n%"ReferencedName"])]

def store : Alg := algorithm n%"React.Store" [n%"object", n%"key", n%"value"] [
  lets n%"ref" (reference (.var n%"object") (.var n%"key")),
  perform (try_ n%"PutValue" [.var n%"ref", .var n%"value"]),
  returns (.var n%"value")]

def delete : Alg := algorithm n%"React.Delete" [n%"object", n%"key"] [
  lets n%"baseObj" (try_ n%"ToObject" [.var n%"object"]),
  lets n%"name" (try_ n%"ToPropertyKey" [.var n%"key"]),
  lets n%"deleteStatus" (.returnIfAbrupt (.internalMethod (.var n%"baseObj") n%"Delete" [.var n%"name"])),
  when (.and [isFalse (.var n%"deleteStatus"), isTrue (active n%"Strict")]) [throws n%"TypeError"],
  returns (.var n%"deleteStatus")]

/-! ## Variables that are declared outside -/

def loadGlobal : Alg := algorithm n%"React.LoadGlobal" [n%"name", n%"typeof"] [
  lets n%"env" (try_ n%"React.Outside" []),
  lets n%"ref" (try_ n%"GetIdentifierReference" [.var n%"env", .var n%"name", active n%"Strict"]),
  when (.and [isTrue (.var n%"typeof"), isTrue (call n%"IsUnresolvableReference" [.var n%"ref"])]) [returns undefined],
  returns (try_ n%"GetValue" [.var n%"ref"])]

def storeGlobal : Alg := algorithm n%"React.StoreGlobal" [n%"name", n%"value"] [
  lets n%"env" (try_ n%"React.Outside" []),
  lets n%"ref" (try_ n%"GetIdentifierReference" [.var n%"env", .var n%"name", active n%"Strict"]),
  perform (try_ n%"PutValue" [.var n%"ref", .var n%"value"]),
  returns (.var n%"value")]

/-! ## Calls -/

/-- The arguments of a call, those of `...a` one by one. -/
def spread : Alg := algorithm n%"React.Spread" [n%"values", n%"kinds"] [
  lets n%"list" (.list []),
  lets n%"index" (int 0),
  loop (isIndex n%"index" n%"values") [
    when (.is (at_ n%"kinds" n%"index") (enum n%"spread")) [
        lets n%"iteratorRecord" (try_ n%"GetIterator" [at_ n%"values" n%"index", enum n%"sync"]),
        lets n%"next" (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"]),
        loop (.not (isEnum n%"next" n%"done")) [
          append (.var n%"next") (.var n%"list"),
          sets (.var n%"next") (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"])]]
      (no := [append (at_ n%"values" n%"index") (.var n%"list")]),
    advance n%"index"],
  returns (.var n%"list")]

/-- What EvaluateCall does when it has the arguments (§13.3.6.2). -/
def callFunction : Alg := algorithm n%"React.Call" [n%"func", n%"thisValue", n%"argList"] [
  when (.not (.isA (.var n%"func") .object)) [throws n%"TypeError"],
  when (isFalse (call n%"IsCallable" [.var n%"func"])) [throws n%"TypeError"],
  returns (try_ n%"Call" [.var n%"func", .var n%"thisValue", .var n%"argList"])]

def callSpread : Alg := algorithm n%"React.CallSpread" [n%"func", n%"thisValue", n%"values", n%"kinds"] [
  lets n%"argList" (try_ n%"React.Spread" [.var n%"values", .var n%"kinds"]),
  returns (try_ n%"React.Call" [.var n%"func", .var n%"thisValue", .var n%"argList"])]

/-- What EvaluateNew does when it has the arguments (§13.3.5.1.1). -/
def construct : Alg := algorithm n%"React.New" [n%"constructor", n%"argList"] [
  when (isFalse (call n%"IsConstructor" [.var n%"constructor"])) [throws n%"TypeError"],
  returns (try_ n%"Construct" [.var n%"constructor", .var n%"argList"])]

def newSpread : Alg := algorithm n%"React.NewSpread" [n%"constructor", n%"values", n%"kinds"] [
  lets n%"argList" (try_ n%"React.Spread" [.var n%"values", .var n%"kinds"]),
  returns (try_ n%"React.New" [.var n%"constructor", .var n%"argList"])]

/-! ## Objects, arrays and templates -/

/-- An object literal. `kinds` and `names` have an element for each member, and `values` has the keys that are computed, too. -/
def object : Alg := algorithm n%"React.Object" [n%"kinds", n%"names", n%"values"] [
  lets n%"object" (call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"Object.prototype")]),
  returns (try_ n%"React.Extend" [.var n%"object", .var n%"kinds", .var n%"names", .var n%"values"])]

/-- The members of an object literal. -/
def extend : Alg := algorithm n%"React.Extend" [n%"object", n%"kinds", n%"names", n%"values"] [
  lets n%"index" (int 0),
  lets n%"operand" (int 0),
  loop (isIndex n%"index" n%"kinds") [
    lets n%"kind" (at_ n%"kinds" n%"index"),
    when (isEnum n%"kind" n%"spread") [
        perform (try_ n%"CopyDataProperties" [.var n%"object", at_ n%"values" n%"operand", .list []])]
      (no := [
        when (.isOneOf (.var n%"kind") [enum n%"computed", enum n%"computed method"]) [
            lets n%"key" (try_ n%"ToPropertyKey" [at_ n%"values" n%"operand"]),
            advance n%"operand"]
          (no := [lets n%"key" (at_ n%"names" n%"index")]),
        lets n%"value" (at_ n%"values" n%"operand"),
        when (.isOneOf (.var n%"kind") [enum n%"method", enum n%"computed method"]) [
            perform (call n%"MakeMethod" [.var n%"value", .var n%"object"]),
            perform (call n%"SetFunctionName" [.var n%"value", .var n%"key"]),
            perform (try_ n%"DefineMethodProperty" [.var n%"object", .var n%"key", .var n%"value", bool true])]
          (no := [
            when (.and [isEnum n%"kind" n%"named", .is (.var n%"key") (.lit (.string u%"__proto__"))]) [
                when (.or [.isA (.var n%"value") .object, .isA (.var n%"value") .null]) [
                  perform (.mustBeNormal (.internalMethod (.var n%"object") n%"SetPrototypeOf" [.var n%"value"]))]]
              (no := [perform (must n%"CreateDataPropertyOrThrow" [.var n%"object", .var n%"key", .var n%"value"])])])]),
    advance n%"operand",
    advance n%"index"],
  returns (.var n%"object")]

/-- An array literal. `values` has nothing for a hole. -/
def array : Alg := algorithm n%"React.Array" [n%"kinds", n%"values"] [
  lets n%"array" (must n%"ArrayCreate" [int 0]),
  lets n%"index" (int 0),
  lets n%"operand" (int 0),
  lets n%"nextIndex" (int 0),
  loop (isIndex n%"index" n%"kinds") [
    lets n%"kind" (at_ n%"kinds" n%"index"),
    when (isEnum n%"kind" n%"hole") [
        advance n%"nextIndex",
        perform (try_ n%"Set" [.var n%"array", .lit (.string u%"length"), .prim .toNumber [.var n%"nextIndex"], bool true])]
      (no := [
        when (isEnum n%"kind" n%"spread") [
            lets n%"iteratorRecord" (try_ n%"GetIterator" [at_ n%"values" n%"operand", enum n%"sync"]),
            lets n%"next" (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"]),
            loop (.not (isEnum n%"next" n%"done")) [
              perform (must n%"CreateDataPropertyOrThrow" [.var n%"array", indexKey n%"nextIndex", .var n%"next"]),
              advance n%"nextIndex",
              sets (.var n%"next") (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"])]]
          (no := [
            perform (must n%"CreateDataPropertyOrThrow" [.var n%"array", indexKey n%"nextIndex", at_ n%"values" n%"operand"]),
            advance n%"nextIndex"]),
        advance n%"operand"]),
    advance n%"index"],
  returns (.var n%"array")]

/-- A call of the function that makes a JSX element. `name` is that of the function, and `more` has the arguments after the properties. -/
def jsx : Alg := algorithm n%"React.Jsx" [n%"name", n%"type", n%"kinds", n%"names", n%"values", n%"more"] [
  lets n%"props" (try_ n%"React.Object" [.var n%"kinds", .var n%"names", .var n%"values"]),
  returns (try_ n%"React.JsxCall" [.var n%"name", .var n%"type", .var n%"props", .var n%"more"])]

/-- The same where the type is a variable from outside, too. -/
def jsxFragment : Alg := algorithm n%"React.JsxFragment" [n%"name", n%"fragment", n%"kinds", n%"names", n%"values", n%"more"] [
  lets n%"props" (try_ n%"React.Object" [.var n%"kinds", .var n%"names", .var n%"values"]),
  lets n%"type" (try_ n%"React.LoadGlobal" [.var n%"fragment", bool false]),
  returns (try_ n%"React.JsxCall" [.var n%"name", .var n%"type", .var n%"props", .var n%"more"])]

/-- The same when the object with the properties is there. -/
def jsxCall : Alg := algorithm n%"React.JsxCall" [n%"name", n%"type", n%"props", n%"more"] [
  lets n%"func" (try_ n%"React.LoadGlobal" [.var n%"name", bool false]),
  returns (try_ n%"React.Call" [.var n%"func", undefined, .prim .listConcat [.list [.var n%"type", .var n%"props"], .var n%"more"]])]

/-- A template. `texts` has one element more than `values`. -/
def template : Alg := algorithm n%"React.Template" [n%"texts", n%"values"] [
  lets n%"text" (.prim .first [.var n%"texts"]),
  lets n%"index" (int 0),
  loop (isIndex n%"index" n%"values") [
    lets n%"middle" (try_ n%"ToString" [at_ n%"values" n%"index"]),
    advance n%"index",
    sets (.var n%"text") (.prim .stringConcat [.var n%"text", .var n%"middle", at_ n%"texts" n%"index"])],
  returns (.var n%"text")]

def toText : Alg := algorithm n%"React.ToText" [n%"value"] [returns (try_ n%"ToString" [.var n%"value"])]

def toKey : Alg := algorithm n%"React.ToKey" [n%"value"] [returns (try_ n%"ToPropertyKey" [.var n%"value"])]

def regExp : Alg := algorithm n%"React.RegExp" [n%"pattern", n%"flags"] [returns (must n%"RegExpCreate" [.var n%"pattern", .var n%"flags"])]

/-! ## Operators -/

/-- The operators that ApplyStringOrNumericBinaryOperator knows. -/
def apply : Alg := algorithm n%"React.Apply" [n%"left", n%"operator", n%"right"] [
  returns (try_ n%"ApplyStringOrNumericBinaryOperator" [.var n%"left", .var n%"operator", .var n%"right"])]

/-- `<` and `>` (§13.10.1): `first` and `second` are the operands as IsLessThan gets them. -/
def less : Alg := algorithm n%"React.Less" [n%"first", n%"second", n%"leftFirst"] [
  lets n%"r" (try_ n%"IsLessThan" [.var n%"first", .var n%"second", .var n%"leftFirst"]),
  when (.isA (.var n%"r") .undefined) [returns (bool false)],
  returns (.var n%"r")]

/-- `>=` and `<=` -/
def notLess : Alg := algorithm n%"React.NotLess" [n%"first", n%"second", n%"leftFirst"] [
  lets n%"r" (try_ n%"IsLessThan" [.var n%"first", .var n%"second", .var n%"leftFirst"]),
  when (.isOneOf (.var n%"r") [bool true, undefined]) [returns (bool false)],
  returns (bool true)]

/-- `==` and `!=` -/
def equal : Alg := algorithm n%"React.Equal" [n%"left", n%"right", n%"answer"] [
  lets n%"r" (try_ n%"IsLooselyEqual" [.var n%"right", .var n%"left"]),
  when (isTrue (.var n%"r")) [returns (.var n%"answer")],
  when (isTrue (.var n%"answer")) [returns (bool false)],
  returns (bool true)]

/-- `===` and `!==` -/
def same : Alg := algorithm n%"React.Same" [n%"left", n%"right", n%"answer"] [
  lets n%"r" (call n%"IsStrictlyEqual" [.var n%"right", .var n%"left"]),
  when (isTrue (.var n%"r")) [returns (.var n%"answer")],
  when (isTrue (.var n%"answer")) [returns (bool false)],
  returns (bool true)]

def isIn : Alg := algorithm n%"React.In" [n%"left", n%"right"] [
  when (.not (.isA (.var n%"right") .object)) [throws n%"TypeError"],
  returns (try_ n%"HasProperty" [.var n%"right", try_ n%"ToPropertyKey" [.var n%"left"]])]

def instanceOf : Alg := algorithm n%"React.InstanceOf" [n%"left", n%"right"] [
  returns (try_ n%"InstanceofOperator" [.var n%"left", .var n%"right"])]

def plus : Alg := algorithm n%"React.Plus" [n%"value"] [returns (try_ n%"ToNumber" [.var n%"value"])]

def numeric : Alg := algorithm n%"React.Numeric" [n%"value"] [returns (try_ n%"ToNumeric" [.var n%"value"])]

def minus : Alg := algorithm n%"React.Minus" [n%"value"] [
  lets n%"oldValue" (try_ n%"ToNumeric" [.var n%"value"]),
  when (.isA (.var n%"oldValue") .number) [returns (call n%"Number::unaryMinus" [.var n%"oldValue"])],
  returns (call n%"BigInt::unaryMinus" [.var n%"oldValue"])]

def complement : Alg := algorithm n%"React.Complement" [n%"value"] [
  lets n%"oldValue" (try_ n%"ToNumeric" [.var n%"value"]),
  when (.isA (.var n%"oldValue") .number) [returns (call n%"Number::bitwiseNOT" [.var n%"oldValue"])],
  returns (call n%"BigInt::bitwiseNOT" [.var n%"oldValue"])]

def negate : Alg := algorithm n%"React.Not" [n%"value"] [
  lets n%"oldValue" (call n%"ToBoolean" [.var n%"value"]),
  when (isTrue (.var n%"oldValue")) [returns (bool false)],
  returns (bool true)]

def typeof : Alg :=
  let text (s : Utf16) := returns (.lit (.string s))
  algorithm n%"React.Typeof" [n%"val"] [
    when (.isA (.var n%"val") .undefined) [text u%"undefined"],
    when (.isA (.var n%"val") .null) [text u%"object"],
    when (.isA (.var n%"val") .string) [text u%"string"],
    when (.isA (.var n%"val") .symbol) [text u%"symbol"],
    when (.isA (.var n%"val") .boolean) [text u%"boolean"],
    when (.isA (.var n%"val") .number) [text u%"number"],
    when (.isA (.var n%"val") .bigint) [text u%"bigint"],
    when (.hasInternalMethod (.var n%"val") n%"Call") [text u%"function"],
    text u%"object"]

/-- `++` and `--`: a List of the value of the expression and the new value of the variable. -/
def update : Alg := algorithm n%"React.Update" [n%"value", n%"isPrefix", n%"increments"] [
  lets n%"oldValue" (try_ n%"ToNumeric" [.var n%"value"]),
  when (.isA (.var n%"oldValue") .number) [
      when (isTrue (.var n%"increments")) [lets n%"newValue" (call n%"Number::add" [.var n%"oldValue", .lit (.number (.rational 1 1))])]
        (no := [lets n%"newValue" (call n%"Number::subtract" [.var n%"oldValue", .lit (.number (.rational 1 1))])])]
    (no := [
      when (isTrue (.var n%"increments")) [lets n%"newValue" (call n%"BigInt::add" [.var n%"oldValue", .lit (.bigint 1)])]
        (no := [lets n%"newValue" (call n%"BigInt::subtract" [.var n%"oldValue", .lit (.bigint 1)])])]),
  when (isTrue (.var n%"isPrefix")) [returns (.list [.var n%"newValue", .var n%"newValue"])],
  returns (.list [.var n%"oldValue", .var n%"newValue"])]

/-! ## Variables that are captured and written later

Each is the binding `value` in an Environment Record of its own. -/

def bound : Expr := .lit (.string u%"value")

def declareContext : Alg := algorithm n%"React.DeclareContext" [n%"hoisted"] [
  lets n%"env" (call n%"NewDeclarativeEnvironment" [.lit .null]),
  perform (.mustBeNormal (.method (.var n%"env") n%"CreateMutableBinding" [bound, bool false])),
  when (isFalse (.var n%"hoisted")) [perform (.mustBeNormal (.method (.var n%"env") n%"InitializeBinding" [bound, undefined]))],
  returns (.var n%"env")]

def loadContext : Alg := algorithm n%"React.LoadContext" [n%"env"] [
  returns (.returnIfAbrupt (.method (.var n%"env") n%"GetBindingValue" [bound, bool true]))]

def storeContext : Alg := algorithm n%"React.StoreContext" [n%"env", n%"value", n%"declares"] [
  when (isTrue (.var n%"declares")) [perform (.mustBeNormal (.method (.var n%"env") n%"InitializeBinding" [bound, .var n%"value"]))]
    (no := [perform (.returnIfAbrupt (.method (.var n%"env") n%"SetMutableBinding" [bound, .var n%"value", bool true]))]),
  returns (.var n%"value")]

def updateContext : Alg := algorithm n%"React.UpdateContext" [n%"env", n%"isPrefix", n%"increments"] [
  lets n%"value" (.returnIfAbrupt (.method (.var n%"env") n%"GetBindingValue" [bound, bool true])),
  lets n%"both" (try_ n%"React.Update" [.var n%"value", .var n%"isPrefix", .var n%"increments"]),
  perform (.returnIfAbrupt (.method (.var n%"env") n%"SetMutableBinding" [bound, .prim .last [.var n%"both"], bool true])),
  returns (.prim .first [.var n%"both"])]

/-! ## Patterns -/

/-- `[a, , ...b]`: a List of the value and of its parts. -/
def arrayPattern : Alg := algorithm n%"React.ArrayPattern" [n%"value", n%"kinds"] [
  lets n%"iteratorRecord" (try_ n%"GetIterator" [.var n%"value", enum n%"sync"]),
  lets n%"parts" (.list [.var n%"value"]),
  lets n%"index" (int 0),
  loop (isIndex n%"index" n%"kinds") [
    lets n%"kind" (at_ n%"kinds" n%"index"),
    when (isEnum n%"kind" n%"hole") [
        when (isFalse (.field (.var n%"iteratorRecord") n%"Done")) [perform (try_ n%"IteratorStep" [.var n%"iteratorRecord"])]]
      (no := [
        when (isEnum n%"kind" n%"spread") [
            lets n%"array" (must n%"ArrayCreate" [int 0]),
            lets n%"n" (int 0),
            loop (isFalse (.field (.var n%"iteratorRecord") n%"Done")) [
              lets n%"next" (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"]),
              when (.not (isEnum n%"next" n%"done")) [
                perform (must n%"CreateDataPropertyOrThrow" [.var n%"array", indexKey n%"n", .var n%"next"]),
                advance n%"n"]],
            append (.var n%"array") (.var n%"parts")]
          (no := [
            lets n%"part" undefined,
            when (isFalse (.field (.var n%"iteratorRecord") n%"Done")) [
              lets n%"next" (try_ n%"IteratorStepValue" [.var n%"iteratorRecord"]),
              when (.not (isEnum n%"next" n%"done")) [sets (.var n%"part") (.var n%"next")]],
            append (.var n%"part") (.var n%"parts")])]),
    advance n%"index"],
  when (isFalse (.field (.var n%"iteratorRecord") n%"Done")) [
    perform (try_ n%"IteratorClose" [.var n%"iteratorRecord", call n%"NormalCompletion" [enum n%"unused"]])],
  returns (.var n%"parts")]

/-- `{ a, b: c, ...d }`: a List of the value and of its parts. -/
def objectPattern : Alg := algorithm n%"React.ObjectPattern" [n%"value", n%"names", n%"rest"] [
  perform (try_ n%"RequireObjectCoercible" [.var n%"value"]),
  lets n%"parts" (.list [.var n%"value"]),
  (fun p => .forEach p n%"name" (.var n%"names") (within p [
    lets n%"v" (try_ n%"GetV" [.var n%"value", .var n%"name"]),
    append (.var n%"v") (.var n%"parts")])),
  when (isTrue (.var n%"rest")) [
    lets n%"restObj" (call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"Object.prototype")]),
    perform (try_ n%"CopyDataProperties" [.var n%"restObj", .var n%"value", .var n%"names"]),
    append (.var n%"restObj") (.var n%"parts")],
  returns (.var n%"parts")]

/-! ## Loops -/

def getIterator : Alg := algorithm n%"React.GetIterator" [n%"value"] [returns (try_ n%"GetIterator" [.var n%"value", enum n%"sync"])]

/-- The next value, as ForIn/OfBodyEvaluation asks for it (§14.7.5.7): a List of whether there is one, and the value. -/
def iteratorNext : Alg := algorithm n%"React.IteratorNext" [n%"iteratorRecord"] [
  when (.isA (.var n%"iteratorRecord") .undefined) [returns (.list [bool false, undefined])],
  lets n%"nextResult" (try_ n%"Call" [.field (.var n%"iteratorRecord") n%"NextMethod", .field (.var n%"iteratorRecord") n%"Iterator"]),
  when (.not (.isA (.var n%"nextResult") .object)) [throws n%"TypeError"],
  lets n%"done" (try_ n%"IteratorComplete" [.var n%"nextResult"]),
  when (isTrue (.var n%"done")) [returns (.list [bool false, undefined])],
  returns (.list [bool true, try_ n%"IteratorValue" [.var n%"nextResult"]])]

def iteratorClose : Alg := algorithm n%"React.IteratorClose" [n%"iteratorRecord"] [
  returns (try_ n%"IteratorClose" [.var n%"iteratorRecord", call n%"NormalCompletion" [undefined]])]

/-- What `for (a in b)` goes over (§14.7.5.6): nothing at all for *undefined* and *null*. -/
def getProperties : Alg := algorithm n%"React.GetProperties" [n%"value"] [
  when (.isOneOf (.var n%"value") [undefined, .lit .null]) [returns undefined],
  lets n%"obj" (must n%"ToObject" [.var n%"value"]),
  lets n%"iterator" (call n%"EnumerateObjectProperties" [.var n%"obj"]),
  lets n%"nextMethod" (must n%"GetV" [.var n%"iterator", .lit (.string u%"next")]),
  returns (.record n%"Iterator Record" [n%"Iterator", n%"NextMethod", n%"Done"] [.var n%"iterator", .var n%"nextMethod", bool false])]

/-! ## Functions

A function object of the program doesn't have the text of its function: the compiler changes that. Its [[ECMAScriptCode]] says which function it is and what it captured, and the slots
that only the text has are `~hidden~`. They come first: with its [[ECMAScriptCode]] it's a function of the program, and from then on nobody may look at these slots (`isOwn`), and a step that
writes one looks whether it is there. MakeConstructor asks whether the function has any code, which it does in both (`Spot.prepares`). -/

/-- As OrdinaryFunctionCreate (§10.2.3), SetFunctionName and MakeConstructor. `name` is ~empty~ for a method. -/
def function : Alg :=
  let slot (s : Name) (e : Expr) := sets (.field (.var n%"F") s) e
  algorithm n%"React.Function" [n%"code", n%"name", n%"length", n%"thisMode", n%"strict", n%"constructs"] [
    lets n%"internalSlotsList" (.prim .slotsOf [enum n%"ECMAScript function object"]),
    lets n%"F" (call n%"OrdinaryObjectCreate" [.lit (.intrinsic n%"Function.prototype"), .var n%"internalSlotsList"]),
    (fun p => .act p .setInternalMethod [.var n%"F", .lit (.field n%"Call"), .lit (.algorithm n%"ECMAScript function object.[[Call]]")]),
    slot n%"SourceText" (enum n%"hidden"),
    slot n%"FormalParameters" (enum n%"hidden"),
    slot n%"Environment" (enum n%"hidden"),
    slot n%"ECMAScriptCode" (.var n%"code"),
    slot n%"Strict" (.var n%"strict"),
    slot n%"ThisMode" (.var n%"thisMode"),
    slot n%"IsClassConstructor" (bool false),
    slot n%"PrivateEnvironment" (.lit .null),
    slot n%"ScriptOrModule" (call n%"GetActiveScriptOrModule" []),
    slot n%"Realm" (.prim .currentRealm []),
    slot n%"HomeObject" undefined,
    slot n%"Fields" (.list []),
    slot n%"PrivateMethods" (.list []),
    slot n%"ClassFieldInitializerName" (enum n%"empty"),
    perform (call n%"SetFunctionLength" [.var n%"F", .var n%"length"]),
    when (.not (isEnum n%"name" n%"empty")) [perform (call n%"SetFunctionName" [.var n%"F", .var n%"name"])],
    when (isTrue (.var n%"constructs")) [perform (call n%"MakeConstructor" [.var n%"F"])],
    returns (.var n%"F")]

/-- What runs in the place of OrdinaryCallEvaluateBody for a function of the program: it takes the arguments as the function has its parameters, `count` of them and an array of the others
if there is a rest, and then `React.Body` is the function itself. -/
def evaluateBody : Alg := algorithm n%"React.EvaluateBody" [n%"F", n%"argumentsList", n%"count", n%"rest"] [
  lets n%"values" (.list []),
  lets n%"index" (int 0),
  loop (.compare .lt (.var n%"index") (.var n%"count")) [
    when (isIndex n%"index" n%"argumentsList") [append (at_ n%"argumentsList" n%"index") (.var n%"values")]
      (no := [append undefined (.var n%"values")]),
    advance n%"index"],
  when (isTrue (.var n%"rest")) [
    lets n%"array" (must n%"ArrayCreate" [int 0]),
    lets n%"n" (int 0),
    loop (isIndex n%"index" n%"argumentsList") [
      perform (must n%"CreateDataPropertyOrThrow" [.var n%"array", indexKey n%"n", at_ n%"argumentsList" n%"index"]),
      advance n%"n",
      advance n%"index"],
    append (.var n%"array") (.var n%"values")],
  returns (try_ n%"React.Body" [.var n%"F", .var n%"values"])]

/-- The function itself. Its steps are those of `ReactCompiler.Program`, so nothing is here. -/
def body : Alg := { algorithm n%"React.Body" [n%"F", n%"values"] [] with body := .untranscribed }

/-! ## All of them

They are linked with ECMA-262 (`Notation.Program.link`) to one program. -/

def all : List Alg := [outside, load, loadForUpdate, store, delete, loadGlobal, storeGlobal, spread, callFunction, callSpread, construct, newSpread, object, extend, array, jsx, jsxFragment, jsxCall, template, toText, toKey, regExp, apply,
  less, notLess, equal, same, isIn, instanceOf, plus, numeric, minus, complement, negate, typeof, update, declareContext, loadContext, storeContext, updateContext, arrayPattern, objectPattern,
  getIterator, iteratorNext, iteratorClose, getProperties, function, evaluateBody, body]

def program : Notation.Program := { algs := .ofEntries (all.map fun a => (a.id, a)) }

end ReactCompiler.Code.Steps
