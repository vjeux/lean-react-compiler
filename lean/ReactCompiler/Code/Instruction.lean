import Ecma.Notation.Algorithm
import ReactCompiler.Flow.Graph

/-!
# The instructions of JavaScript

These are the kinds of `InstructionValue` of React Compiler (`HIR.ts`), all of them but `LoadLocal`, `StoreLocal` and `DeclareLocal`, which only go about variables
(`ReactCompiler.Action`). An instruction is told apart from its operands: `Op` is "load the property `x`", and the object is an argument. Each one says which arguments it has, in the
order of the evaluation. What they do is in `ReactCompiler.Code.Steps`.

Some things are different from `HIR.ts`, where it is not clear from the instruction what the program does:

- A function says what name its object gets. In JavaScript that depends on where the expression stands: `const f = () => 1` makes one that is called `f`.
- `loadGlobal` says whether it stands below `typeof`, where a variable that nobody declared is no error.
- `iteratorNext` and `nextPropertyOf` end with whether there is one more, and write it into a variable.
- An instruction can be what a part of a longer expression does, where the order matters: `toText` is what `${a}` does with `a` before the next part is evaluated.
-/

namespace ReactCompiler.Code

open Ecma (Utf16)
open Ecma.Notation (NumberLit)

/-- The functions of a program are numbered, in the order in which they begin in the source. -/
abbrev Fn := Nat

/-- A value that is written out. -/
inductive Primitive where
  | undefined
  | null
  | boolean (b : Bool)
  | number (x : NumberLit)
  | string (s : Utf16)
deriving DecidableEq, Repr

instance : Inhabited Primitive := ⟨.undefined⟩

inductive BinaryOperator where
  | add | subtract | multiply | divide | remainder | power
  | leftShift | rightShift | rightShiftZero | and | or | xor
  | less | greater | lessEqual | greaterEqual
  | equal | notEqual | same | notSame
  | in | instanceof
deriving DecidableEq, Repr, Inhabited

inductive UnaryOperator where
  | plus | minus | not | complement | typeof | void
  /-- What `++` and `--` do first: the value as a Number or a BigInt. -/
  | numeric
deriving DecidableEq, Repr, Inhabited

/-- One of the arguments of a call, or of the elements of an array. -/
inductive Item where
  | one
  /-- `...a`: all that one gets by going over it. -/
  | spread
  /-- `[a, , b]`: nothing. There is no argument for it. -/
  | hole
deriving DecidableEq, Repr, Inhabited

/-- A property in an object literal. -/
inductive Member where
  /-- `name: value`, where the name is written out. `__proto__: value` sets the prototype. -/
  | named (name : Property)
  /-- `["__proto__"]: value` and `{ __proto__ }` don't, and nor does any other way to write the name. -/
  | plain (name : Property)
  /-- `[key]: value`. There are two arguments for it. -/
  | computed
  /-- `name() { … }`, whose value comes from `objectMethod`. -/
  | method (name : Property)
  /-- `[key]() { … }` -/
  | computedMethod
  /-- `...a` -/
  | spread
deriving DecidableEq, Repr, Inhabited

/-- A variable that is declared outside of all functions that are compiled. -/
inductive Global where
  /-- `import name from 'module'` -/
  | importDefault (name module : String)
  /-- `import * as name from 'module'` -/
  | importNamespace (name module : String)
  /-- `import { imported as name } from 'module'` -/
  | importSpecifier (name module imported : String)
  /-- Declared in the same file. -/
  | moduleLocal (name : String)
  /-- Not declared there. -/
  | global (name : String)
deriving DecidableEq, Repr, Inhabited

def Global.name : Global → String
  | .importDefault n _ | .importNamespace n _ | .importSpecifier n _ _ | .moduleLocal n | .global n => n

inductive FunctionForm where
  /-- `() => …` -/
  | arrow
  /-- `function () { … }`, and a function declaration -/
  | expression
  /-- `{ f() { … } }` -/
  | method
deriving DecidableEq, Repr, Inhabited

/-- What one sees of a function object without calling it, and how it takes its arguments. -/
structure FunctionShape where
  form : FunctionForm
  /-- The value of its property `name`. A method gets it with its key. -/
  name : Utf16
  /-- The value of its property `length`: how many parameters come before the first one with a default, or before the rest. -/
  length : Nat
  /-- How many parameters it has, without the one for the rest. -/
  params : Nat
  rest : Bool
  strict : Bool
deriving DecidableEq, Repr

instance : Inhabited FunctionShape := ⟨⟨.arrow, .ofString "", 0, 0, false, true⟩⟩

/-- What a pattern takes from a value. Nested patterns and defaults are instructions of their own. -/
inductive Pattern where
  /-- `[a, , ...b]` -/
  | array (items : List Item)
  /-- `{ a, b: c, ...d }`: the names, and whether what is left goes into one more variable. -/
  | object (names : List Property) (rest : Bool)
deriving DecidableEq, Repr, Inhabited

/-- The tag of a JSX expression. -/
inductive Tag where
  /-- `<div>` -/
  | builtin (name : String)
  /-- `<Foo>`. There is an argument for it. -/
  | value
deriving DecidableEq, Repr, Inhabited

/-- A part of a template as it is written, and what it means. The second one is missing where an escape sequence is wrong, which only a tagged template can have. -/
structure Quasi where
  raw : Utf16
  cooked : Option Utf16
deriving DecidableEq, Repr

inductive Op where
  /-- No arguments. -/
  | primitive (value : Primitive)
  /-- Text between JSX tags. No arguments. -/
  | jsxText (text : Utf16)
  /-- The two operands. -/
  | binary (operator : BinaryOperator)
  /-- The operand. -/
  | unary (operator : UnaryOperator)
  /-- The value, which stays as it is. -/
  | typeCast
  /-- The function, and then the arguments. -/
  | call (args : List Item)
  /-- The object, its method, and then the arguments. -/
  | methodCall (args : List Item)
  /-- The constructor, and then the arguments. -/
  | new (args : List Item)
  /-- `jsx(tag, { … }, key)`, which is what Babel's automatic runtime makes of a JSX expression: the tag if it is a value, the values of the properties as in `object`, and `more` other ones, of
  which the first is the key. Without `props` the object is made before, and is an argument. `via` is the import that has the function of React. It's read right before the element is made. -/
  | jsx (via : Global) (tag : Tag) (props : Option (List Member)) (more : Nat)
  /-- `jsx(Fragment, { … }, key)`: the values of the properties, and the same others. `Fragment` is an import from React, too, and read at the same time as `via`. -/
  | jsxFragment (via fragment : Global) (props : List Member) (more : Nat)
  /-- The values, one for each member, and before it the key if that is computed. -/
  | object (members : List Member)
  /-- The object of a literal that isn't complete, and the values of some more members. In `{ ...a, b: f() }` the properties of `a` are copied before `f` is called. Ends with the object. -/
  | extend (members : List Member)
  /-- The elements, but for the holes. -/
  | array (items : List Item)
  /-- No arguments. -/
  | regExp (pattern flags : Utf16)
  /-- `import.meta`. No arguments. -/
  | metaProperty (object property : String)
  /-- The object. -/
  | propertyLoad (property : Property)
  /-- The object and the key. -/
  | computedLoad
  /-- The same for `o[k] += 1`, which reads and writes: the key becomes one only once, after the object was looked at. Ends with the value, and writes the key into a variable. -/
  | loadForUpdate
  /-- The object and the value, which is also the result. -/
  | propertyStore (property : Property)
  /-- The object, the key and the value, which is also the result. -/
  | computedStore
  /-- The object. -/
  | propertyDelete (property : Property)
  /-- The object and the key. -/
  | computedDelete
  /-- No arguments. With `typeof` the value is *undefined* if nobody declared the variable. -/
  | loadGlobal (binding : Global) (typeof : Bool := false)
  /-- The value, which is also the result. -/
  | storeGlobal (name : String)
  /-- What the function captures: the values, and for a variable that is written after that, where it is (`declareContext`). -/
  | function (fn : Fn) (shape : FunctionShape)
  /-- The same for a method, which has no name and no object yet. -/
  | objectMethod (fn : Fn) (shape : FunctionShape)
  /-- The function. -/
  | taggedTemplate (quasi : Quasi)
  /-- The values between the parts. -/
  | template (quasis : List Quasi)
  /-- The value as text, as in a template. -/
  | toText
  /-- The value as the key of a property, as in `{ [key]: value }`. -/
  | toKey
  /-- The value. -/
  | await
  /-- What to go over. Ends with an Iterator Record, which only the next three can use. -/
  | getIterator
  /-- The Iterator Record. Ends with whether there is a value, and writes it. -/
  | iteratorNext
  /-- The Iterator Record. Tells the iterator that nobody asks for more. -/
  | iteratorClose
  /-- What to go over in `for (a in b)`. Ends with an Iterator Record. -/
  | getProperties
  /-- That one. Ends with whether there is a name, and writes it. -/
  | nextPropertyOf
  /-- `++a` or `a++` of a variable: its value. Ends with the value of the expression, and writes the new one. -/
  | update (isPrefix : Bool) (increments : Bool)
  /-- Makes a variable that a function captures and somebody writes later. Ends with where it is, and the other instructions for it have that as their first argument. With `hoisted` it
  can't be read before it is written. -/
  | declareContext (hoisted : Bool)
  /-- Where it is. -/
  | loadContext
  /-- Where it is, and the value, which is also the result. With `declares` it is the declaration, and otherwise an assignment, which is an error before the declaration. -/
  | storeContext (declares : Bool)
  /-- `++a` or `a++` of such a variable: where it is. -/
  | updateContext (isPrefix : Bool) (increments : Bool)
  /-- The value. Writes one variable for each part. -/
  | destructure (pattern : Pattern)
  /-- No arguments. -/
  | debugger
  /-- What is there instead of the array for a call of `useMemo` or `useCallback` that was left out (`Code/Forget.lean`): what was in it. It does nothing. `id` is the variable of the call. -/
  | startMemoize (id : Nat)
  /-- Where the value of that call was there. No arguments. The value is in the instruction before this one, a copy, so that nobody has to read it here. It does nothing either. -/
  | finishMemoize (id : Nat)
  /-- Something that the compiler doesn't know. -/
  | unsupported (what : String)
deriving DecidableEq, Repr

instance : Inhabited Op := ⟨.debugger⟩

/-- Questions about values that need no instruction. -/
inductive Ask where
  /-- Yes, whatever the value is. -/
  | always
  /-- Is it true? -/
  | truth
  | falsehood
  /-- Is it neither *null* nor *undefined*? -/
  | present
  /-- Are the two the same, as `===` says? -/
  | same
deriving DecidableEq, Repr, Inhabited

end ReactCompiler.Code
