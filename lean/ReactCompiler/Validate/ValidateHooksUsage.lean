import ReactCompiler.Choose.InferTypes
import ReactCompiler.Flow.Dominators

/-!
# validateHooksUsage

React knows a hook by its number among the calls of hooks in a render. So hooks are only called, each one in every render, and not by a function within the component
(`ValidateHooksUsage.ts`).
-/

namespace ReactCompiler.Validate

open Std (TreeMap)
open Choose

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
  found : List (Loc × String) := []

def conditional : String :=
  "Hooks must always be called in a consistent order, and may not be called conditionally. See the Rules of Hooks (https://react.dev/warnings/invalid-hook-call-warning)"

def asValue : String :=
  "Hooks may not be referenced as normal values, they must be called. See https://react.dev/reference/rules/react-calls-components-and-hooks#never-pass-around-hooks-as-regular-values"

def dynamic : String :=
  "Hooks must be the same function on every render, but this value may change over time to a different function. See https://react.dev/reference/rules/react-calls-components-and-hooks#dont-dynamically-use-hooks"

def nested : String :=
  "Hooks must be called at the top level in the body of a function component or custom hook, and may not be called within function expressions. See the Rules of Hooks (https://react.dev/warnings/invalid-hook-call-warning)"

section
variable {Op Ask : Type} (C : Context Op Ask) (types : Types)

def hasHookName (x : Place) : Bool := (C.name x.decl).any isHookName

namespace Hooks

def set (s : Hooks) (x : Place) (v : Value) : Hooks := { s with values := s.values.insert x.id v }

def value (s : Hooks) (x : Place) : Value :=
  let v := s.values.getD x.id .local
  if hasHookName C x then v.join .maybeHook else v

/-- A call that isn't in every render is worse than all else. -/
def complain (s : Hooks) (reason : String) (x : Place) : Hooks := match s.found.find? fun (l, _) => l.stop != 0 && l = x.loc with
  | none => { s with found := s.found ++ [(x.loc, reason)] }
  | some _ => if reason = conditional then { s with found := s.found.map fun (l, r) => (l, if l = x.loc then reason else r) } else s

/-- The variable is used, and not called. -/
def use (s : Hooks) (x : Place) : Hooks := if s.values[x.id]? = some .hook then s.complain asValue x else s

/-- `always` says whether the block is a part of every render. -/
def call (always : Bool) (s : Hooks) (x : Place) : Hooks :=
  let v := s.value C x
  if (v = .hook || v = .maybeHook) && !always then (s.set x .wrong).complain conditional x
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

def instr (always : Bool) (s : Hooks) (i : Graph.Instr Op) : Hooks := match C.look i with
  | .load x | .loadContext x => s.copy C x i.lvalue
  | .store _ x y | .storeContext _ x y => s.write C y x i.lvalue
  | .loadGlobal _ => s.set i.lvalue (if (types.hook? i.lvalue).isSome then .hook else .global)
  | .loadProperty x p => s.set i.lvalue (part (s.value C x) (match p with | .name n => isHookName n | .index _ => false))
  | .loadElement x _ => let s := s.use x; s.set i.lvalue ((s.value C i.lvalue).join (s.value C x))
  | .pattern _ _ _ x =>
    let s := s.use x
    let v := s.value C x
    i.writes.foldl (fun s y => s.set y (taken v (hasHookName C y))) s
  | .call f xs => (xs.filterMap Arg.place?).foldl use (s.call C always f)
  | .callMethod x f xs => (x :: xs.filterMap Arg.place?).foldl use (s.call C always f)
  | .function _ | .objectMethod _ => s
  | look => i.writes.foldl (fun s x => s.set x (s.value C x)) ((if look matches .declareContext .. then [] else i.action.reads).foldl use s)

/-- No function within the component calls a hook. -/
partial def inside (f : Graph.Function Op Ask) : List Complaint := (f.blocks.flatMap Graph.Block.instrs).flatMap fun i => match C.look i with
  | .function g | .objectMethod g => ((C.function g).map inside).getD []
  | .call g _ | .callMethod _ g _ => (types.hook? g).toList.map fun h => .at .hooks nested g.loc (some s!"Cannot call {if h = "Custom" then "hook" else h} within a function expression")
  | _ => []

end Hooks

def validateHooksUsage (f : Graph.Function Op Ask) : List Complaint :=
  let always := f.unconditionalBlocks
  let start : Hooks := f.params.foldl (fun s p => s.set p.place (s.value C p.place)) {}
  let (s, within) := f.blocks.foldl (init := (start, ([] : List Complaint))) fun (s, within) b =>
    let s := b.phis.foldl (init := s) fun s φ =>
      let v := if hasHookName C φ.place then Value.maybeHook else .local
      s.set φ.place (φ.operands.foldl (fun v (_, x) => match s.values[x.id]? with
        | some w => v.join w
        | none => v) v)
    let s := b.instrs.foldl (Hooks.instr C types (always.contains b.id)) s
    let fns := b.instrs.filterMap fun i => match C.look i with
      | .function g | .objectMethod g => C.function g
      | _ => none
    (b.last.variables.foldl Hooks.use s, within ++ fns.flatMap (Hooks.inside C types))
  within ++ s.found.map fun (l, reason) => .at .hooks reason l

end

end ReactCompiler.Validate
