import ReactCompiler.Choose.Look

/-!
# Types, and what a call does

What React Compiler knows of values: what kind of thing one is, and for the functions and hooks that it knows what a call does with its arguments (`Types.ts`, `ObjectShape.ts`,
`AliasingEffects.ts`).
-/

namespace ReactCompiler.Choose

inductive Ty where
  | primitive
  /-- `shape` is its name in the table of what is known of functions and objects. -/
  | function (shape : Option String) (returns : Ty) (isConstructor : Bool := false)
  | object (shape : Option String)
  /-- Nothing is known of it. A call can give anything. -/
  | poly
  /-- The method of an object literal. -/
  | method
  /-- It isn't known yet. -/
  | var (id : Nat)
  /-- One of these, where ways come together. -/
  | phi (operands : List Ty)
  /-- What `object.name` is, or any property without a `name`. `objectName` is the variable of the object. -/
  | property (object : Ty) (objectName : String) (name : Option Property)
deriving Repr, Inhabited

/-- What can be done with a value. -/
inductive ValueKind where
  | maybeFrozen
  /-- Nobody changes it any more. -/
  | frozen
  /-- It can't be changed at all. -/
  | primitive
  | global
  | mutable
  /-- A variable that a function captures, seen from within. -/
  | context
deriving DecidableEq, Repr, Inhabited

/-- Why a value can't be changed, for messages. -/
inductive Reason where
  | global | jsxCaptured | hookCaptured | hookReturn | effect | knownReturnSignature | context | state | reducerState | reactiveFunctionArgument | other
deriving DecidableEq, Repr, Inhabited

/-- How far a change goes. -/
inductive Change where
  /-- The object itself. -/
  | plain
  /-- And all that is in it. -/
  | transitive
deriving DecidableEq, Repr, Inhabited

/-- What the compiler has to say about a function, and where. -/
structure Complaint where
  reason : String
  description : Option String := none
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

mutual

/-- What an instruction does with its values (`AliasingEffect`). The places are variables. -/
inductive Fx where
  | create (into : Place) (value : ValueKind) (reason : Reason)
  /-- What one gets from another value, and of its kind. -/
  | createFrom (source into : Place)
  /-- The function with this number, which captures these. -/
  | createFunction (captures : List Place) (fn : Nat) (into : Place)
  /-- It is the same value. -/
  | assign (source into : Place)
  /-- It can be the same value. So who changes `into` changes `source`. -/
  | alias (source into : Place)
  /-- The same for a call of an unknown function. A change along this way is only a possible one. -/
  | maybeAlias (source into : Place)
  /-- It is put into the other value. So who changes `into` with all that is in it changes `source`. -/
  | capture (source into : Place)
  /-- The same when nobody changes `source` any more. -/
  | immutableCapture (source into : Place)
  | apply (receiver function : Place) (mutatesFunction : Bool) (args : List Arg) (into : Place) (signature : Option Signature) (loc : Loc)
  | freeze (x : Place) (reason : Reason) (alreadyFrozen : Bool := false)
  /-- With `conditionally` only when the value can be changed, and otherwise that is an error. `assignsCurrent` is for `a.current = b`. -/
  | mutate (how : Change) (conditionally : Bool) (x : Place) (assignsCurrent : Bool := false)
  /-- Changes something that can't be changed. -/
  | mutateFrozen (x : Place) (why : Complaint)
  | mutateGlobal (x : Place) (why : Complaint)
  | impure (x : Place) (why : Complaint)
  /-- It is called or shown in this render, and not later. -/
  | render (x : Place)

/-- What a call does. The numbers of the variables stand for the object, the arguments, and the value of the call. -/
inductive Aliasing where
  | mk (receiver : Nat) (params : List Nat) (rest : Option Nat) (returns : Nat) (temporaries : List Nat) (effects : List Fx)

/-- What is known of a function (`FunctionSignature`). -/
inductive Signature where
  | mk (params : List Effect) (rest : Option Effect) (callee : Effect) (returns : Ty) (value : ValueKind) (reason : Reason) (hook : Option String) (noAlias changesOnlyForArgs impure impureIfNoArgs : Bool)
      (name : Option String) (incompatible : Option String) (aliasing : Option Aliasing)

end

deriving instance Repr for Fx, Aliasing, Signature

instance : Inhabited Fx := ⟨.render default⟩
instance : Inhabited Signature := ⟨.mk [] none .read .poly .mutable .other none false false false false none none none⟩

/-- The same as a record. What isn't said only looks at its arguments, and gives a primitive value. -/
structure Call where
  params : List Effect := []
  rest : Option Effect := some .read
  callee : Effect := .read
  returns : Ty := .primitive
  value : ValueKind := .primitive
  /-- Why the value can't be changed. -/
  reason : Reason := .other
  hook : Option String := none
  /-- Nobody else keeps the arguments. -/
  noAlias : Bool := false
  /-- It changes the object only when an argument can be changed, or is a function that changes what it gets. -/
  changesOnlyForArgs : Bool := false
  impure : Bool := false
  impureIfNoArgs : Bool := false
  name : Option String := none
  /-- Why it can't be used in a component that is compiled. -/
  incompatible : Option String := none
  aliasing : Option Aliasing := none

def Call.signature (c : Call) : Signature :=
  .mk c.params c.rest c.callee c.returns c.value c.reason c.hook c.noAlias c.changesOnlyForArgs c.impure c.impureIfNoArgs c.name c.incompatible c.aliasing

def Signature.call : Signature → Call
  | .mk params rest callee returns value reason hook noAlias changesOnlyForArgs impure impureIfNoArgs name incompatible aliasing =>
    { params, rest, callee, returns, value, reason, hook, noAlias, changesOnlyForArgs, impure, impureIfNoArgs, name, incompatible, aliasing }

/-- What is known of a function or an object. -/
structure Shape where
  properties : List (String × Ty) := []
  function : Option Signature := none
deriving Inhabited

end ReactCompiler.Choose
