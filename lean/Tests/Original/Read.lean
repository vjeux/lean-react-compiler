import Lean.Data.Json
import ReactCompiler.Flow.Trees
import ReactCompiler.Choose.Look
import ReactCompiler.Complaint

/-!
# What React Compiler makes of its own test inputs

Reads what `tests/original/graphs.js` has written: for each function its graph or its tree after each pass, with what is known of the variables then.
-/

namespace Tests.Original

open Lean (Json)
open ReactCompiler

/-- An instruction by its kind in `HIR.ts`, and what it is beside its operands. -/
structure Op where
  kind : String
  shape : List String := []
  function : Option Nat := none
deriving DecidableEq, Repr, Inhabited

/-- What a branch asks. The original doesn't say it there. -/
inductive Ask where
  | truth | other | same
deriving DecidableEq, Repr, Inhabited

/-- Only the algorithms are compared, so the instructions have no meaning. -/
@[reducible] def M : Meaning where
  Op := Op
  Value := Unit
  World := Unit
  Going := Unit
  Choice := Unit
  Fn := Nat
  Ask := Ask
  answer _ _ := true
  undefined := ()
  parts _ := []
  start _ _ _ := ()
  step _ := .stops
  back _ _ _ := ()

abbrev Function := Graph.Function Op Ask
abbrev TreeFunction := Tree.Function Op Ask

/-- What an instruction does with its values, as text: by the number of the instruction, and for the end of a block by that of the terminal. -/
abbrev Effects := Std.TreeMap Nat (List String)

structure Variable where
  decl : Nat
  name : Option String
  type : String
  /-- When its value can change. -/
  first : Nat
  stop : Nat
  /-- The scope that has the same range, and the one that it's in. -/
  owner : Option Nat
  scope : Option Nat
deriving Inhabited

/-- A function after a pass, with those within it. A function has the number of its first block, which no pass changes. -/
structure Stage where
  name : String
  main : Nat := 0
  functions : Std.TreeMap Nat Function := {}
  effects : Std.TreeMap Nat Effects := {}
  /-- What a call of a function does. -/
  calls : Std.TreeMap Nat (List String) := {}
  tree : Option TreeFunction := none
  vars : Std.TreeMap Nat Variable := {}
  /-- The instructions of each scope. -/
  scopes : List (Nat × Nat × Nat) := []
deriving Inhabited

abbrev R := StateT Stage (Except String)

def str (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?
def nat (j : Json) (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
def arr (j : Json) (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
def bool (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption == some (.bool true)
def has (j : Json) (k : String) : Option Json := match j.getObjVal? k with
  | .ok .null | .error _ => none
  | .ok v => some v
def at' (j : Json) (i : Nat) : Except String Json := j.getArrVal? i
def nats (j : Json) (k : String) : Except String (List Nat) := do (← arr j k).mapM (·.getNat?)
def strs (j : Json) (k : String) : Except String (List String) := do (← arr j k).mapM (·.getStr?)
def nat? (j : Json) : Option Nat := j.getNat?.toOption

def effectOf : String → Effect
  | "freeze" => .freeze | "read" => .read | "capture" => .capture | "mutate-iterator?" => .mutateIteratorMaybe | "mutate?" => .mutateMaybe | "mutate" => .mutate | "store" => .store
  | _ => .unknown

def place (j : Json) : Except String Place := do
  return { id := ← (← at' j 0).getNat?, decl := ← (← at' j 1).getNat?, effect := effectOf (← (← at' j 2).getStr?), reactive := (← (← at' j 3).getNat?) == 1,
           loc := ⟨← (← at' j 4).getNat?, ← (← at' j 5).getNat?⟩ }
def places (j : Json) (k : String) : Except String (List Place) := do (← arr j k).mapM place
def place? (j : Json) : Except String (Option Place) := match j with
  | .null => .ok none
  | j => some <$> place j
def locOf (j : Json) : Loc := match arr j "loc" with
  | .ok [a, b] => ⟨(nat? a).getD 0, (nat? b).getD 0⟩
  | _ => {}

def kindOf : String → Kind
  | "Const" => .const | "Let" => .let | "Catch" => .catch | "HoistedConst" => .hoistedConst | "HoistedLet" => .hoistedLet | "HoistedFunction" => .hoistedFunction | "Function" => .function
  | _ => .reassign

def scope (j : Json) : Except String (Scope Ask) := do
  let dependencies ← (← arr j "dependencies").mapM fun d => do
    let path ← (← (← at' d 1).getArr?).toList.mapM fun p => do return ({ property := .name (← (← at' p 0).getStr?), optional := (← at' p 1) == .bool true } : PathStep)
    return ({ place := ← place (← at' d 0), path } : Dependency)
  let declarations ← (← arr j "declarations").mapM fun d => do return (← place (← at' d 0), ← (← at' d 1).getNat?)
  let earlyReturn ← match has j "earlyReturn" with
    | some e => do
      let x ← place (← at' e 0)
      pure (some { ask := Ask.other, test := x, value := x, label := ← (← at' e 1).getNat? })
    | none => pure none
  return { id := ← nat j "id", first := ← nat j "start", stop := ← nat j "end", dependencies, declarations, reassignments := ← places j "reassignments", earlyReturn, merged := ← nats j "merged" }

def terminal (handlers : Std.TreeMap Nat Place) (j : Json) : Except String (Graph.Terminal Ask) := do
  let n (k : String) := nat j k
  let p (k : String) : Except String Place := do place (← j.getObjVal? k)
  match ← str j "kind" with
  | "unsupported" => return .unsupported
  | "unreachable" => return .unreachable
  | "throw" => return .throw (← p "value")
  | "return" => return .return (match str j "returnVariant" with | .ok "Void" => .void | .ok "Implicit" => .implicit | _ => .explicit) (← p "value")
  | "goto" => return .goto (match str j "variant" with | .ok "Break" => .break | .ok "Continue" => .continue | _ => .try) (← n "block")
  | "if" => return .if .truth (← p "test") (← n "consequent") (← n "alternate") (← n "fallthrough")
  | "branch" => return .branch .other (← p "test") (← n "consequent") (← n "alternate") (← n "fallthrough")
  | "switch" => return .switch .same (← p "test") (← (← arr j "cases").mapM fun c => do return ⟨← place? (← at' c 0), ← (← at' c 1).getNat?⟩) (← n "fallthrough")
  | "do-while" => return .doWhile (← n "loop") (← n "test") (← n "fallthrough")
  | "while" => return .while (← n "test") (← n "loop") (← n "fallthrough")
  | "for" => return .for (← n "init") (← n "test") (n "update").toOption (← n "loop") (← n "fallthrough")
  | "for-of" => return .forOf (← n "init") (← n "test") (← n "loop") (← n "fallthrough")
  | "for-in" => return .forIn (← n "init") (← n "loop") (← n "fallthrough")
  | "logical" => return .logical (← n "test") (← n "fallthrough")
  | "ternary" => return .ternary (← n "test") (← n "fallthrough")
  | "optional" => return .optional (bool j "optional") (← n "test") (← n "fallthrough")
  | "label" => return .label (← n "block") (← n "fallthrough")
  | "sequence" => return .sequence (← n "block") (← n "fallthrough")
  | "maybe-throw" => return .maybeThrow (← n "continuation") ((n "handler").toOption.map fun h => { block := h, binding := handlers[h]? })
  | "try" => return .try (← n "block") (← match has j "handlerBinding" with | some x => some <$> place x | none => pure none) (← n "handler") (← n "fallthrough")
  | "scope" => return .scope (← scope (← j.getObjVal? "scope")) (← n "block") (← n "fallthrough")
  | "pruned-scope" => return .prunedScope (← scope (← j.getObjVal? "scope")) (← n "block") (← n "fallthrough")
  | k => throw s!"terminal {k}"

def params (j : Json) : Except String (List Graph.Param) := do (← arr j "params").mapM fun p => do return { place := ← place (← at' p 0), rest := (← at' p 1) == .bool true }

mutual

partial def action (j : Json) : R (Action Op) := do
  if let some x := has j "load" then return .load (← place x)
  if let .ok k := str j "store" then return .store (kindOf k) (← place (← j.getObjVal? "to")) (← place (← j.getObjVal? "from"))
  if let .ok k := str j "declare" then return .declare (kindOf k) (← place (← j.getObjVal? "to"))
  let function ← match has j "function" with
    | some f => some <$> graph f
    | none => pure none
  return .op { kind := ← str j "op", shape := ← strs j "shape", function } (← places j "args") (kindOf ((str j "kind").toOption.getD "")) ((places j "targets").toOption.getD [])

/-- Reads a function and those within it, and gives its number. -/
partial def graph (j : Json) : R Nat := do
  let me ← nat j "entry"
  let blocks ← arr j "blocks"
  let handlers : Std.TreeMap Nat Place := blocks.foldl (init := {}) fun m b => match b.getObjVal? "last" with
    | .ok t => match str t "kind", nat t "handler", has t "handlerBinding" with
      | .ok "try", .ok h, some x => match place x with
        | .ok x => m.insert h x
        | .error _ => m
      | _, _, _ => m
    | .error _ => m
  let mut effects : Effects := {}
  let mut out := []
  for b in blocks do
    let mut instrs := []
    for i in ← arr b "instrs" do
      let id ← nat i "id"
      instrs := { id, lvalue := ← place (← i.getObjVal? "lvalue"), action := ← action i, loc := locOf i } :: instrs
      if let .ok es := strs i "effects" then effects := effects.insert id es
    let last ← b.getObjVal? "last"
    let lastId ← nat last "id"
    if let .ok es := strs last "effects" then effects := effects.insert lastId es
    let phis ← (← arr b "phis").mapM fun p => do
      let operands ← (← (← at' p 1).getArr?).toList.mapM fun o => do return (← (← at' o 0).getNat?, ← place (← at' o 1))
      return ({ place := ← place (← at' p 0), operands } : Graph.Phi)
    let kind : Graph.BlockKind := match str b "kind" with
      | .ok "value" => .value | .ok "loop" => .loop | .ok "sequence" => .sequence | .ok "catch" => .catch | _ => .block
    out := { id := ← nat b "id", kind, preds := ← nats b "preds", phis, instrs := instrs.reverse, last := ← terminal handlers last, lastId } :: out
  let kind : Graph.FunctionKind := match str j "kind" with
    | .ok "Component" => .component | .ok "Hook" => .hook | _ => .other
  let f : Function := { name := (str j "name").toOption, kind, context := ← places j "context", params := ← params j, returns := ← place (← j.getObjVal? "returns"), entry := me,
                        blocks := out.reverse, async := bool j "async", generator := bool j "generator" }
  if (← get).functions.contains me then throw s!"two functions begin with the block {me}"
  modify fun s => { s with functions := s.functions.insert me f, effects := s.effects.insert me effects, calls := match strs j "effects" with | .ok es => s.calls.insert me es | .error _ => s.calls }
  return me

end

mutual

partial def value (j : Json) : R (Tree.Value Op Ask) := do
  if has j "logical" |>.isSome then return .logical .other (← value (← j.getObjVal? "left")) (← value (← j.getObjVal? "right"))
  if let some t := has j "conditional" then return .conditional .other (← value t) (← value (← j.getObjVal? "yes")) (← value (← j.getObjVal? "no"))
  if has j "sequence" |>.isSome then return .sequence (← (← arr j "sequence").mapM instr) (← value (← j.getObjVal? "value"))
  if (has j "optional").isSome then
    match ← value (← j.getObjVal? "value") with
    | .sequence [i] v => return .optional (bool j "optional") .other i v
    | _ => throw "an optional value of another form"
  return .action (← action j)

partial def instr (j : Json) : R (Tree.Instr Op Ask) := do return ⟨← nat j "id", ← place? (← j.getObjVal? "lvalue"), ← value (← j.getObjVal? "value"), locOf j⟩

end

mutual

partial def statements (j : Json) : R (List (Tree.Stmt Op Ask)) := do (← j.getArr?).toList.mapM statement

partial def statement (j : Json) : R (Tree.Stmt Op Ask) := do
  if let some i := has j "instr" then return .instr (← instr i)
  if let some s := has j "scope" then return .scope (← scope s) (← statements (← j.getObjVal? "body"))
  if let some s := has j "pruned-scope" then return .prunedScope (← scope s) (← statements (← j.getObjVal? "body"))
  let v (k : String) : R (Tree.Value Op Ask) := do value (← j.getObjVal? k)
  let b (k : String) : R (List (Tree.Stmt Op Ask)) := do statements (← j.getObjVal? k)
  let p (k : String) : Except String Place := do place (← j.getObjVal? k)
  let how : Tree.Target := match str j "targetKind" with
    | .ok "implicit" => .implicit | .ok "labeled" => .labeled | _ => .unlabeled
  let t : Tree.Terminal Op Ask ← match ← str j "terminal" with
    | "break" => pure (.break (← nat j "target") how)
    | "continue" => pure (.continue (← nat j "target") how)
    | "return" => pure (.return (← p "value"))
    | "throw" => pure (.throw (← p "value"))
    | "if" => pure (.if .truth (← p "test") (← b "consequent") (← match has j "alternate" with | some _ => some <$> b "alternate" | none => pure none))
    | "switch" => pure (.switch .same (← p "test") (← (← arr j "cases").mapM fun c => do return ⟨← place? (← at' c 0), ← statements (← at' c 1)⟩))
    | "do-while" => pure (.doWhile (← b "loop") .other (← v "test"))
    | "while" => pure (.while .other (← v "test") (← b "loop"))
    | "for" => pure (.for (← v "init") .other (← v "test") (← match has j "update" with | some _ => some <$> v "update" | none => pure none) (← b "loop"))
    | "for-of" => pure (.forOf (← v "init") .other (← v "test") (← b "loop"))
    | "for-in" => pure (.forIn .other (← v "init") (← b "loop"))
    | "label" => pure (.label (← b "block"))
    | "try" => pure (.try (← b "block") (← match has j "handlerBinding" with | some x => some <$> place x | none => pure none) (← b "handler"))
    | k => throw s!"terminal {k}"
  let label ← match has j "label" with
    | some l => pure (some { id := ← (← at' l 0).getNat?, implicit := (← at' l 1) == .bool true })
    | none => pure none
  return .terminal t label (← nat j "id") {}

end

def stage (j : Json) : Except String Stage := do
  let vars ← (← arr j "vars").mapM fun v => do
    let name := (← at' v 2).getStr?.toOption
    let owner := nat? (← at' v 6)
    let scope := nat? (← at' v 7)
    let x : Variable := { decl := ← (← at' v 1).getNat?, name, type := ← (← at' v 3).getStr?, first := ← (← at' v 4).getNat?, stop := ← (← at' v 5).getNat?, owner, scope }
    return (← (← at' v 0).getNat?, x)
  let scopes ← (← arr j "scopes").mapM fun s => do return (← (← at' s 0).getNat?, ← (← at' s 1).getNat?, ← (← at' s 2).getNat?)
  let start : Stage := { name := ← str j "name", vars := .ofList vars, scopes }
  let read : R Unit := do match has j "graph" with
    | some g =>
      let main ← graph g
      modify fun s => { s with main }
    | none =>
      let t ← j.getObjVal? "tree"
      let tree : TreeFunction := { name := (str t "name").toOption, params := ← params t, body := ← statements (← t.getObjVal? "body") }
      modify fun s => { s with tree := some tree }
  return (← read.run start).2

def categoryOf : String → Category
  | "Hooks" => .hooks | "CapitalizedCalls" => .capitalizedCalls | "StaticComponents" => .staticComponents | "UseMemo" => .useMemo | "VoidUseMemo" => .voidUseMemo
  | "PreserveManualMemo" => .preserveManualMemo | "MemoDependencies" => .memoDependencies | "IncompatibleLibrary" => .incompatibleLibrary | "Immutability" => .immutability | "Globals" => .globals
  | "Refs" => .refs | "EffectDependencies" => .effectDependencies | "EffectExhaustiveDependencies" => .effectExhaustiveDependencies | "EffectSetState" => .effectSetState
  | "EffectDerivationsOfState" => .effectDerivationsOfState | "ErrorBoundaries" => .errorBoundaries | "Purity" => .purity | "RenderSetState" => .renderSetState | "Invariant" => .invariant
  | "Syntax" => .syntax | "UnsupportedSyntax" => .unsupportedSyntax | "Config" => .config | "Gating" => .gating | "Suppression" => .suppression | "FBT" => .fbt | _ => .todo

def complaint (j : Json) : Except String Complaint := do
  let reason ← (← at' j 1).getStr?
  let notes ← (← (← at' j 3).getArr?).toList.mapM fun n => do
    let loc ← match ← at' n 0 with
      | .null => pure none
      | l => do pure (some ⟨← (← at' l 0).getNat?, ← (← at' l 1).getNat?⟩)
    return (loc, ← (← at' n 1).getStr?)
  return { category := categoryOf (← (← at' j 0).getStr?), reason, description := (← at' j 2).getStr?.toOption, notes }

structure File where
  /-- The functions, each with its stages, and what the original says of it. -/
  functions : List (List Stage × List Complaint)
  /-- The options that are on. -/
  options : List String
  /-- The source, its name, and the text that people see when there is a mistake in it. -/
  printed : Option (String × String × String)

def file (text : String) : Except String File := do
  let j ← Json.parse text
  let options := match j.getObjVal? "config" with
    | .ok (.obj o) => o.toList.filterMap fun (k, v) => if v == .bool true then some k else none
    | _ => []
  let says ← (← arr j "says").mapM fun s => do (← s.getArr?).toList.mapM complaint
  let functions ← (← arr j "functions").mapM fun f => do (← f.getArr?).toList.mapM stage
  let printed := do return (← (str j "source").toOption, ← (str j "file").toOption, ← (str j "expected").toOption)
  return { functions := functions.zip says, options, printed }

end Tests.Original
