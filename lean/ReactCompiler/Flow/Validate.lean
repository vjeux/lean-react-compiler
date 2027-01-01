import ReactCompiler.Flow.Dominators

/-!
# The Rules of React, as far as they show in the graph

`validateHooksUsage` refuses: a function about which it has something to say is left alone. `validateNoCapitalizedCalls`, `validateNoJSXInTryStatement` and `validateStaticComponents` are
advice. They look for what usually is a mistake, and no theorem needs them.

They are for any kind of instruction, too: `Look` is what they have to know of one.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

/-- What the compiler has to say about a function, and where. -/
structure Complaint where
  reason : String
  description : Option String := none
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

namespace Validate

/-- What these passes see of an instruction that isn't about variables alone. -/
inductive Look (Fn : Type) where
  /-- The value of a variable that is declared outside of all components. -/
  | global (name : String)
  /-- Reads a variable that nested functions have, too: the first argument. -/
  | read
  /-- Writes such a variable: the first argument gets the value of the second one. -/
  | write
  /-- `a.name` -/
  | property (name : String)
  /-- `a[b]` -/
  | element
  /-- `[b, c] = a` -/
  | pattern
  /-- Calls its first argument. -/
  | call
  /-- `a.b(c)`. The second argument is the method. -/
  | method
  | new
  | function (fn : Fn)
  | objectMethod (fn : Fn)
  /-- `tag` is the argument that is the component. -/
  | jsx (tag : Option Nat)
  | other
deriving Repr, Inhabited

/-- What they know of a program beside its functions. -/
structure Context (Op Ask Fn : Type) where
  look : Op → Look Fn
  /-- The function that an instruction makes. -/
  function : Fn → Option (Graph.Function Op Ask)
  /-- The name of a variable of the source, by `Place.decl`. -/
  name : Nat → Option String
  /-- For a variable that is a hook, by its type: which one. -/
  hook : Nat → Option String

variable {Op Ask Fn : Type} (C : Context Op Ask Fn)

def isHookName (name : String) : Bool := match name.toList with
  | 'u' :: 's' :: 'e' :: c :: _ => ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
  | _ => false

def Context.hasHookName (x : Place) : Bool := (C.name x.decl).any isHookName

/-- The arguments of an instruction, but for one. -/
def without (n : Nat) (xs : List Place) : List Place := xs.take n ++ xs.drop (n + 1)

/-! ## Hooks -/

/-- What a value can be. When two ways come together, the first one of these counts. -/
inductive Value where
  /-- A hook that was already used in a wrong way. -/
  | wrong
  /-- A hook: by its type, or something with a name like one that comes from a module. -/
  | hook
  /-- Something local with a name like one. -/
  | maybeHook
  /-- From outside of the component. -/
  | global
  | local
deriving DecidableEq, Repr, Inhabited

def Value.join (a b : Value) : Value := if a.ctorIdx ≤ b.ctorIdx then a else b

structure Hooks where
  values : TreeMap Nat Value := {}
  /-- At most one for each place of the source. -/
  found : List Complaint := []

def conditional : String :=
  "Hooks must always be called in a consistent order, and may not be called conditionally. See the Rules of Hooks (https://react.dev/warnings/invalid-hook-call-warning)"

def asValue : String :=
  "Hooks may not be referenced as normal values, they must be called. See https://react.dev/reference/rules/react-calls-components-and-hooks#never-pass-around-hooks-as-regular-values"

def dynamic : String :=
  "Hooks must be the same function on every render, but this value may change over time to a different function. See https://react.dev/reference/rules/react-calls-components-and-hooks#dont-dynamically-use-hooks"

def nested : String :=
  "Hooks must be called at the top level in the body of a function component or custom hook, and may not be called within function expressions. See the Rules of Hooks (https://react.dev/warnings/invalid-hook-call-warning)"

namespace Hooks

def set (s : Hooks) (x : Place) (v : Value) : Hooks := { s with values := s.values.insert x.id v }

def value (s : Hooks) (x : Place) : Value :=
  let v := s.values.getD x.id .local
  if C.hasHookName x then v.join .maybeHook else v

/-- A call that isn't in every render is worse than all else. -/
def complain (s : Hooks) (reason : String) (x : Place) : Hooks := match s.found.find? (x.loc != {} && ·.loc = x.loc) with
  | none => { s with found := s.found ++ [{ reason, loc := x.loc }] }
  | some _ => if reason = conditional then { s with found := s.found.map fun c => if c.loc = x.loc then { c with reason } else c } else s

/-- The variable is used, and not called. -/
def use (s : Hooks) (x : Place) : Hooks := if s.values[x.id]? = some .hook then s.complain asValue x else s

/-- `unconditional` says whether the block is a part of every render. -/
def call (unconditional : Bool) (s : Hooks) (x : Place) : Hooks :=
  let v := s.value C x
  if (v = .hook || v = .maybeHook) && !unconditional then (s.set x .wrong).complain conditional x
  else if v = .maybeHook then s.complain dynamic x
  else s

/-- What one gets from a value by a name. -/
def part (v : Value) (isHook : Bool) : Value := match v with
  | .wrong => .wrong
  | .hook => if isHook then .hook else .local
  | .maybeHook => .maybeHook
  | .global => if isHook then .hook else .global
  | .local => if isHook then .maybeHook else .local

/-- What a pattern gets from it. -/
def taken (v : Value) (isHook : Bool) : Value := match v with
  | .hook => .hook
  | v => part v isHook

def copy (s : Hooks) (source target : Place) : Hooks := let s := s.use source; s.set target (s.value C source)

def write (s : Hooks) (source target result : Place) : Hooks :=
  let s := s.use source
  let v := (s.value C source).join (s.value C target)
  (s.set target v).set result v

def plain (s : Hooks) (i : Graph.Instr Op) : Hooks := i.writes.foldl (fun s x => s.set x (s.value C x)) (i.action.reads.foldl use s)

def instr (unconditional : Bool) (s : Hooks) (i : Graph.Instr Op) : Hooks := match i.action with
  | .load x => s.copy C x i.lvalue
  | .store _ x y => s.write C y x i.lvalue
  | .declare _ _ => s.plain C i
  | .op o xs _ _ => match C.look o, xs with
    | .global _, _ => s.set i.lvalue (if (C.hook i.lvalue.id).isSome then .hook else .global)
    | .read, x :: _ => s.copy C x i.lvalue
    | .write, x :: y :: _ => s.write C y x i.lvalue
    | .property name, x :: _ => s.set i.lvalue (part (s.value C x) (isHookName name))
    | .element, x :: _ => let s := s.use x; s.set i.lvalue ((s.value C i.lvalue).join (s.value C x))
    | .pattern, x :: _ =>
      let s := s.use x
      let v := s.value C x
      i.writes.foldl (fun s y => s.set y (taken v (C.hasHookName y))) s
    | .call, x :: xs => xs.foldl use (s.call C unconditional x)
    | .method, x :: m :: xs => (x :: xs).foldl use (s.call C unconditional m)
    | .function _, _ | .objectMethod _, _ => s
    | _, _ => s.plain C i

/-- No function within the component calls a hook. -/
def inside : Nat → Graph.Function Op Ask → List Complaint
  | 0, _ => []
  | n + 1, f => (f.blocks.flatMap Graph.Block.instrs).flatMap fun i => match i.action with
    | .op o xs _ _ =>
      let called : Option Place := match C.look o with
        | .call => xs[0]?
        | .method => xs[1]?
        | _ => none
      match C.look o, called.bind fun x => (C.hook x.id).map (x, ·) with
      | .function g, _ | .objectMethod g, _ => ((C.function g).map (inside n)).getD []
      | _, some (x, kind) => [{ reason := nested, description := s!"Cannot call {if kind = "Custom" then "hook" else kind} within a function expression", loc := x.loc }]
      | _, none => []
    | _ => []

end Hooks

end Validate

open Validate in
/-- Hooks are only called, each one in every render, and not by a function within the component. `depth` is for functions within functions. -/
def validateHooksUsage {Op Ask Fn : Type} (C : Context Op Ask Fn) (f : Graph.Function Op Ask) (depth : Nat := 100) : List Complaint :=
  let always := f.unconditionalBlocks
  let start : Hooks := f.params.foldl (fun s p => s.set p.place (s.value C p.place)) {}
  let (s, within) := f.blocks.foldl (init := (start, ([] : List Complaint))) fun (s, within) b =>
    let s := b.phis.foldl (init := s) fun s φ =>
      let v := if C.hasHookName φ.place then Value.maybeHook else .local
      s.set φ.place (φ.operands.foldl (fun v (_, x) => match s.values[x.id]? with
        | some w => v.join w
        | none => v) v)
    let s := b.instrs.foldl (Hooks.instr C (always.contains b.id)) s
    let fns := b.instrs.filterMap fun i => match i.action with
      | .op o _ _ _ => match C.look o with
        | .function g | .objectMethod g => C.function g
        | _ => none
      | _ => none
    (b.last.variables.foldl Hooks.use s, within ++ fns.flatMap (Hooks.inside C depth))
  within ++ s.found

/-! ## Advice -/

namespace Validate

def isCapital (name : String) : Bool := name.toList.head?.any fun c => 'A' ≤ c && c ≤ 'Z'

def capitalized : String :=
  "Capitalized functions are reserved for components, which must be invoked with JSX. If this is a component, render it with JSX. Otherwise, ensure that it has no hook calls and rename it to begin with a lowercase letter. Alternatively, if you know for a fact that this function is not a component, you can allowlist it via the compiler config"

end Validate

open Validate in
/-- Components are written as JSX, and not called. `allowed` are the names with a capital letter that are none. -/
def validateNoCapitalizedCalls {Op Ask Fn : Type} (C : Context Op Ask Fn) (allowed : String → Bool) (f : Graph.Function Op Ask) : List Complaint :=
  let (_, _, out) := (f.blocks.flatMap Graph.Block.instrs).foldl (init := (({} : TreeMap Nat String), ({} : TreeMap Nat String), ([] : List Complaint))) fun (globals, properties, out) i =>
    let bad (name : String) : List Complaint := { reason := capitalized, description := s!"{name} may be a component", loc := i.loc } :: out
    match i.action with
    | .op o xs _ _ => match C.look o, xs with
      | .global name, _ => (if isCapital name && name.toUpper != name && !allowed name then globals.insert i.lvalue.id name else globals, properties, out)
      | .property name, _ => (globals, if isCapital name then properties.insert i.lvalue.id name else properties, out)
      | .call, x :: _ => (globals, properties, ((globals[x.id]?).map bad).getD out)
      | .method, _ :: m :: _ => (globals, properties, ((properties[m.id]?).map bad).getD out)
      | _, _ => (globals, properties, out)
    | _ => (globals, properties, out)
  out.reverse

open Validate in
/-- React renders a component after the one that has made its element is done, so that a `try` around the JSX catches nothing. -/
def validateNoJSXInTryStatement {Op Ask Fn : Type} (C : Context Op Ask Fn) (f : Graph.Function Op Ask) : List Complaint :=
  let (_, out) := f.blocks.foldl (init := (([] : List Nat), ([] : List Complaint))) fun (around, out) b =>
    let around := around.filter (· != b.id)
    let found := if around.isEmpty then [] else b.instrs.filterMap fun i => match i.action with
      | .op o _ _ _ => if C.look o matches .jsx _ then some { reason := "Avoid constructing JSX within try/catch", loc := i.loc } else none
      | _ => none
    (match b.last with
      | .try _ _ handler _ => handler :: around
      | _ => around, out ++ found)
  out

open Validate in
/-- A component that is made in a render is another one in the next render, and loses its state. -/
def validateStaticComponents {Op Ask Fn : Type} (C : Context Op Ask Fn) (f : Graph.Function Op Ask) : List Complaint :=
  let returns (g : Graph.Function Op Ask) : Bool := g.blocks.any fun b => b.last matches .return .explicit _ | .return .implicit _
  let (_, _, out) := f.blocks.foldl (init := (({} : TreeSet Nat), ({} : TreeMap Nat Fn), ([] : List Complaint))) fun (made, functions, out) b =>
    let made := b.phis.foldl (init := made) fun made φ => if φ.operands.any fun (_, x) => made.contains x.id then made.insert φ.place.id else made
    b.instrs.foldl (init := (made, functions, out)) fun (made, functions, out) i =>
      let x := i.lvalue.id
      match i.action with
      | .load y => (if made.contains y.id then made.insert x else made, functions, out)
      | .store _ z y => (if made.contains y.id then (made.insert x).insert z.id else made, functions, out)
      | .declare _ _ => (made, functions, out)
      | .op o xs _ _ => match C.look o, xs with
        | .function g, _ => (made.insert x, functions.insert x g, out)
        | .call, y :: _ =>
          -- one that only throws gives nothing
          let nothing := ((functions[y.id]?).bind C.function).any fun g => !g.async && !g.generator && !returns g
          (if nothing then made else made.insert x, functions, out)
        | .new, _ | .method, _ => (made.insert x, functions, out)
        | .jsx (some n), _ => match xs[n]? with
          | some tag => (made, functions, if made.contains tag.id then { reason := "Cannot create components during render", loc := tag.loc } :: out else out)
          | none => (made, functions, out)
        | _, _ => (made, functions, out)
  out.reverse

end ReactCompiler
