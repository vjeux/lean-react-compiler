import ReactCompiler.Flow.Graph

/-!
# What the passes that choose the blocks see of an instruction

These passes find out which values change, until when, and which of them belong together (`ReactCompiler.Choose`). They only make a proposal, so nobody has to trust them, and nothing is proved
of them. What decides is the check of the blocks.

They follow React Compiler closely, and look at an instruction as it does in `InstructionValue`. So they are for any kind of instructions that somebody can describe in this way.
-/

namespace ReactCompiler.Choose

/-- A variable that is declared outside of all functions that are compiled (`NonLocalBinding`). -/
inductive Binding where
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

def Binding.name : Binding → String
  | .importDefault n _ | .importNamespace n _ | .importSpecifier n _ _ | .moduleLocal n | .global n => n

/-- One of the arguments of a call, or of the elements of an array. -/
inductive Arg where
  | one (x : Place)
  /-- `...x` -/
  | spread (x : Place)
  /-- `[a, , b]` -/
  | hole
deriving DecidableEq, Repr, Inhabited

def Arg.place? : Arg → Option Place
  | .one x | .spread x => some x
  | .hole => none

/-- What a pattern takes from a value. -/
inductive Part where
  /-- By its name, or its place in an array. Without one the name is computed. -/
  | one (name : Option String) (x : Place)
  /-- All that is left. -/
  | rest (x : Place)
deriving DecidableEq, Repr, Inhabited

def Part.place : Part → Place
  | .one _ x | .rest x => x

/-- A dependency as somebody has given it to `useMemo` or `useCallback` (`ManualMemoDependency`). -/
structure Given where
  /-- A variable of the component, or the name of one that is declared outside. -/
  root : Place ⊕ String
  path : List PathStep := []
  /-- Its value is known, and a pass has put that where the variable was read. -/
  isConstant : Bool := false
  loc : Loc := {}
deriving DecidableEq, Repr

inductive Look where
  | load (x : Place)
  | store (kind : Kind) (target x : Place)
  | declare (kind : Kind) (target : Place)
  /-- A variable that a function captures and somebody writes later is a place of its own, which `target` is. -/
  | loadContext (x : Place)
  | storeContext (kind : Kind) (target x : Place)
  | declareContext (kind : Kind) (target : Place)
  | updateContext (target : Place)
  /-- `x++` -/
  | update (target x : Place)
  /-- A literal: its text when it is one, and whether it is `null` or `undefined`. -/
  | primitive (text : Option String := none) (isNothing : Bool := false)
  | jsxText
  | template (parts : List Place)
  /-- `operator` as it is written. -/
  | unary (operator : String) (x : Place)
  /-- `operator` as it is written. -/
  | binary (operator : String) (x y : Place)
  /-- The same value, as far as TypeScript is concerned. -/
  | typeCast (x : Place)
  | loadGlobal (binding : Binding)
  | storeGlobal (name : String) (x : Place)
  | loadProperty (object : Place) (name : Property)
  | loadElement (object key : Place)
  /-- It writes the name of the property, too. -/
  | loadForUpdate (object key target : Place)
  | storeProperty (object : Place) (name : Property) (x : Place)
  | storeElement (object key x : Place)
  | deleteProperty (object : Place) (name : Property)
  | deleteElement (object key : Place)
  | array (elements : List Arg)
  /-- `keys` are the names that are computed, and `members` the values. `spreads` are those of them after `...`. With `hasPrototype` there is a `__proto__: value`, and what one reads from the object
  can come from that. -/
  | object (keys members : List Place) (spreads : List Place := []) (hasPrototype : Bool := false)
  /-- More members for an object that isn't complete, which is the value as well. -/
  | extend (object : Place) (keys members : List Place) (spreads : List Place := [])
  | pattern (kind : Kind) (isArray : Bool) (parts : List Part) (x : Place)
  | call (callee : Place) (args : List Arg)
  | callMethod (receiver method : Place) (args : List Arg)
  | new (callee : Place) (args : List Arg)
  | taggedTemplate (tag : Place)
  /-- Functions are numbers. -/
  | function (fn : Nat)
  | objectMethod (fn : Nat)
  /-- `tag` is there for a component. An attribute without a name is a spread. `parts` are objects that are only there for this, such as the array of its children. -/
  | jsx (tag : Option Place) (tagName : String) (attributes : List (Option String × Place)) (children : List Place) (parts : List Place := [])
  | jsxFragment (children : List Place) (parts : List Place := [])
  | await (x : Place)
  | getIterator (x : Place)
  /-- Gives the next element of `x`. -/
  | iteratorNext (iterator x : Place)
  /-- Gives a name. -/
  | nextPropertyOf (x : Place)
  /-- An iterator over the names of the properties. -/
  | getProperties (x : Place)
  /-- Writes the next element of `collection`, or the next name without one. The value says whether there is one. -/
  | advance (iterator : Place) (collection : Option Place) (target : Place)
  | close (iterator : Place) (collection : Option Place)
  | regExp
  | metaProperty
  | debugger
  /-- Where a call of `useMemo` or `useCallback` was, with the dependencies that were given, and where they are. -/
  | startMemoize (id : Nat) (dependencies : List Given) (loc : Option Loc := none)
  | finishMemoize (id : Nat) (x : Place)
  | unsupported
deriving Repr, Inhabited

/-- What the passes know of a program beside its graphs. -/
structure Context (Op Ask : Type) where
  look : Graph.Instr Op → Look
  function : Nat → Option (Graph.Function Op Ask)
  /-- The name of a variable of the source, by `Place.decl`. -/
  name : Nat → Option String
  /-- An instruction that can be left out when nobody uses its value. -/
  idle : Op → Bool

/-- Which wrong dependencies it says something about. -/
inductive Report where
  | off | all | missing | extra
deriving DecidableEq, Repr, Inhabited

/-- React Compiler's options that matter here, with their defaults. -/
structure Config where
  /-- Calls of `useMemo` and `useCallback` are left out where the blocks remember the same. -/
  dropManualMemoization : Bool := true
  /-- A call of `useMemo` or `useCallback` keeps at least what it kept. -/
  preserveManualMemoization : Bool := true
  /-- Hooks don't change what they get. -/
  hooksFollowRules : Bool := true
  /-- What a function captures is frozen with it. -/
  freezeFunctions : Bool := true
  /-- A variable with a name such as `inputRef` is a ref. -/
  refsByName : Bool := true
  /-- One with a name such as `setCount` is the setter of a state. -/
  settersByName : Bool := false
  /-- Functions that want their arguments written out. -/
  macros : List String := []
  /-- There is `useKeyedState`, for a message. -/
  keyedState : Bool := false
  /-- Code that runs although nobody calls it can change something (`Look.hidden`). The original doesn't expect that everywhere. -/
  hiddenCode : Bool := true
  /-- How something is used says what it is (`Types.sure`). -/
  typesByUse : Bool := true
  /- The mistakes that it looks for. -/
  validateHooksUsage : Bool := true
  validateRefAccessDuringRender : Bool := true
  validateNoSetStateInRender : Bool := true
  validateExhaustiveMemoizationDependencies : Bool := true
  validateExhaustiveEffectDependencies : Report := .off
  validateNoImpureFunctionsInRender : Bool := false
  /-- With the names that are allowed. -/
  validateNoCapitalizedCalls : Option (List String) := none
  /- And what it only gives advice about. -/
  validateNoJSXInTryStatements : Bool := false
  validateStaticComponents : Bool := false
deriving Repr, Inhabited

/-- `useName` -/
def isHookName (name : String) : Bool := match name.toList with
  | 'u' :: 's' :: 'e' :: c :: _ => ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  | _ => false

end ReactCompiler.Choose
