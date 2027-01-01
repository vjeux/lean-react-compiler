import Tests.Original.Look
import ReactCompiler.Flow.Assert
import ReactCompiler.Flow.BuildReactiveFunction
import ReactCompiler.Flow.BuildReactiveScopeTerminalsHIR
import ReactCompiler.Flow.ConstantPropagation
import ReactCompiler.Flow.DeadCodeElimination
import ReactCompiler.Flow.ExtractScopeDeclarationsFromDestructuring
import ReactCompiler.Flow.FlattenScopes
import ReactCompiler.Flow.PropagateEarlyReturns
import ReactCompiler.Flow.PruneMaybeThrows
import ReactCompiler.Flow.PruneUnusedLValues
import ReactCompiler.Flow.PruneUnusedLabels
import ReactCompiler.Flow.PruneUnusedLabelsHIR
import ReactCompiler.Flow.RewriteInstructionKindsBasedOnReassignment
import ReactCompiler.Flow.Scopes
import ReactCompiler.Flow.StabilizeBlockIds

/-!
# The passes of `Flow` on the graphs of the original

Each pass gets what the original has before it. What it gives goes through the check, and is compared with what the original has after it. The numbers of variables and blocks can be others:
both functions are written down with numbers by where something occurs first, and then the two texts have to be the same.
-/

namespace Tests.Original

open Std (TreeMap)
open ReactCompiler ReactCompiler.Choose

/-! ## What the original knows of its instructions -/

def numberText (x : Float) : Option String :=
  if x.isNaN then some "NaN" else if x.isInf then some (if x > 0 then "Infinity" else "-Infinity")
  else if x == 0 then some (if 1 / x < 0 then "-0" else "0")
  else if x.floor == x && x.abs < 1e15 then some (if x < 0 then s!"-{x.abs.toUInt64}" else s!"{x.abs.toUInt64}")
  else none

def numberOf (s : String) : Option Float :=
  if s == "-0" then some (-0.0)
  else if let some i := s.toInt? then some (.ofInt i)
  else match s.splitOn "." with
    | [a, b] => do
      let part := Float.ofNat (← b.toNat?) / Float.pow 10 (.ofNat b.length)
      let whole := Float.ofInt (← a.toInt?)
      return if a.startsWith "-" then whole - part else whole + part
    | _ => none

/-- What an operator gives for two constants. Each is a kind and a text. -/
def binary (op : String) : String × String → String × String → Option (String × String)
  | (t, v), (t', v') =>
    let same := t == t' && (v == v' || t == "number" && numberOf v == numberOf v') && v != "NaN"
    let truth (b : Bool) := some ("boolean", toString b)
    match op with
    | "===" => truth same
    | "!==" => truth !same
    | _ => match t, t' with
      | "string", "string" => if op == "+" then some ("string", v ++ v') else none
      | "number", "number" => do
        let (a, b) := (← numberOf v, ← numberOf v')
        let number (x : Float) := (numberText x).map ("number", ·)
        match op with
        | "+" => number (a + b) | "-" => number (a - b) | "*" => number (a * b) | "/" => number (a / b) | "**" => number (a.pow b)
        | "<" => truth (a < b) | "<=" => truth (a ≤ b) | ">" => truth (a > b) | ">=" => truth (a ≥ b)
        | _ => none
      | _, _ => none

def isTrue : String × String → Bool
  | ("undefined", _) | ("null", _) | ("boolean", "false") | ("number", "0") | ("number", "-0") | ("number", "NaN") | ("string", "") => false
  | _ => true

/-- A variable outside of the function is a constant there, and an instruction that only reads can be left out. So this isn't what `ReactCompiler.Code.knows` knows, and it isn't right: here
only the algorithms are compared. -/
def theirKnows : Knows Op Ask where
  Const := Op
  undefined := { kind := "Primitive", shape := ["undefined", "undefined"] }
  literal := some
  gives o cs := do
    let primitive : String × String → Op := fun (t, v) => { kind := "Primitive", shape := [t, v] }
    let value (c : Option Op) : Option (String × String) := do match ← c with
      | { kind := "Primitive", shape := [t, v], .. } => some (t, v)
      | _ => none
    match o.kind, o.shape, cs with
    | "Primitive", _, [] | "LoadGlobal", _, [] => some o
    | "TemplateLiteral", [s], [] => some (primitive ("string", s))
    | "UnaryExpression", ["!"], [c] => return primitive ("boolean", toString !(isTrue (← value c)))
    | "UnaryExpression", ["-"], [c] => match ← value c with
      | ("number", v) => return primitive ("number", ← numberText (-(← numberOf v)))
      | _ => none
    | "PropertyLoad", ["length", _], [c] => match ← value c with
      | ("string", s) => return primitive ("number", toString s.length)
      | _ => none
    | "BinaryExpression", [op], [a, b] => return primitive (← binary op (← value a) (← value b))
    | _, _, _ => none
  idle o := idle.contains o.kind
  calm o := ["Primitive", "ArrayExpression", "ObjectExpression"].contains o.kind
  answer
    | .truth, { kind := "Primitive", shape := [t, v], .. } | .other, { kind := "Primitive", shape := [t, v], .. } => some (isTrue (t, v))
    | _, _ => none
  turns o cs :=
    let isName (s : String) := !s.isEmpty && !s.front.isDigit && s.all fun c => c.isAlphanum || c == '_' || c == '$'
    match (cs[1]?.join).map fun (c : Op) => (c.kind, c.shape) with
    | some ("Primitive", [t, v]) => if !(t == "number" || t == "string" && isName v) then none else match o.kind with
      | "ComputedLoad" => some ({ kind := "PropertyLoad", shape := [v, t] }, [0])
      | "ComputedStore" => some ({ kind := "PropertyStore", shape := [v, t] }, [0, 2])
      | _ => none
    | _ => none

/-! ## A function as text -/

/-- The numbers by where something occurs first. -/
structure Numbers where
  vars : TreeMap Nat Nat := {}
  decls : TreeMap Nat Nat := {}
  blocks : TreeMap Nat Nat := {}

abbrev W := StateM Numbers

def var (x : Place) : W String := do
  let s ← get
  let (n, d) := (s.vars.getD x.id s.vars.size, s.decls.getD x.decl s.decls.size)
  set { s with vars := s.vars.insert x.id n, decls := s.decls.insert x.decl d }
  return s!"${n}:{d}"

def vars (xs : List Place) : W String := return ", ".intercalate (← xs.mapM var)

def blockNumber (b : Nat) : W Nat := do
  let s ← get
  let n := s.blocks.getD b s.blocks.size
  set { s with blocks := s.blocks.insert b n }
  return n

/-- Something that isn't always there. -/
def maybe {α : Type} (x : Option α) (text : α → W String) (none : String := "") : W String := match x with
  | some x => text x
  | .none => return none

def actionText : Action Op → W String
  | .load x => var x
  | .store k x y => return s!"{reprStr k} {← var x} = {← var y}"
  | .declare k x => return s!"{reprStr k} {← var x}"
  | .op o xs k ys => return s!"{o.kind} {o.shape} {o.function.getD 0} ({← vars xs}) {if ys.isEmpty then "" else reprStr k} ({← vars ys})"

def graphTerminal (t : Graph.Terminal Ask) : W String := do
  let places ← vars t.places
  let mut blocks : TreeMap Nat Nat := {}
  for b in t.blocks do blocks := blocks.insert b (← blockNumber b)
  let plain : Graph.Terminal Ask := match t.mapPlaces fun _ => { id := 0 } with
    | .scope s b f => .scope { id := s.id } b f
    | .prunedScope s b f => .prunedScope { id := s.id } b f
    | t => t
  return s!"{reprStr (plain.mapBlocks fun b => blocks.getD b b)} ({places})"

/-- Each line with the place where it is, by its own numbers. -/
def graphText (f : Function) : List (String × String) := Id.run <| (do
    f.blocks.forM fun b => discard (blockNumber b.id)
    let mut out := [("the function", s!"({← vars (f.params.map (·.place))}) ({← vars f.context})")]
    for b in f.blocks do
      let preds := (← b.preds.mapM blockNumber).mergeSort
      out := (s!"block {b.id}", s!"{reprStr b.kind} from {preds}") :: out
      for φ in b.phis do
        let place ← var φ.place
        let ways := ((← φ.operands.mapM fun (p, x) => return (← blockNumber p, x)).mergeSort fun a b => a.1 ≤ b.1)
        out := (s!"block {b.id}", s!"{place} is {← ways.mapM fun (p, x) => return s!"{p} {← var x}"}") :: out
      for i in b.instrs do out := (s!"instruction {i.id}", s!"{← var i.lvalue} := {← actionText i.action}") :: out
      out := (s!"end of block {b.id}", ← graphTerminal b.last) :: out
    return out.reverse : W _).run' {}

mutual
partial def valueText' : Tree.Value Op Ask → W String
  | .action a => actionText a
  | .logical _ l r => return s!"({← valueText' l} and then {← valueText' r})"
  | .conditional _ t y n => return s!"({← valueText' t} ? {← valueText' y} : {← valueText' n})"
  | .sequence is v => return s!"({"; ".intercalate (← is.mapM instrText)}; {← valueText' v})"
  | .optional o _ i v => return s!"({← instrText i} {if o then "?." else "."} {← valueText' v})"
partial def instrText (i : Tree.Instr Op Ask) : W String := return s!"[{i.id}] {← maybe i.lvalue var "_"} := {← valueText' i.value}"
end

/-- What comes before a loop, or what it goes over. The loop gets the value of the last instruction, whether that has a variable or not. -/
def loopText : Tree.Value Op Ask → W String
  | .sequence is _ => do
    let last : List (Tree.Instr Op Ask) := is.getLast?.toList.map fun i => { i with lvalue := none }
    return "; ".intercalate (← (is.dropLast ++ last).mapM instrText)
  | v => valueText' v

mutual
partial def stmtText : Tree.Stmt Op Ask → W (List String)
  | .instr i => return [← instrText i]
  | .scope s b => return [s!"scope {s.id} \{"] ++ (← stmtsText b) ++ ["}"]
  | .prunedScope s b => return [s!"pruned {s.id} \{"] ++ (← stmtsText b) ++ ["}"]
  | .terminal t l n _ => do
    let label ← maybe l fun l => return s!"{← blockNumber l.id}{if l.implicit then "" else "!"}: "
    return s!"[{n}] {label}" :: (← terminalText t)
partial def stmtsText (ss : List (Tree.Stmt Op Ask)) : W (List String) := return (← ss.mapM stmtText).flatten
partial def terminalText : Tree.Terminal Op Ask → W (List String)
  | .break l how => return [s!"break {← blockNumber l} {reprStr how}"]
  | .continue l how => return [s!"continue {← blockNumber l} {reprStr how}"]
  | .return x => return [s!"return {← var x}"]
  | .throw x => return [s!"throw {← var x}"]
  | .switch _ x cs => return [s!"switch {← var x}"] ++ (← cs.mapM fun c => do
      let test ← maybe c.test (fun x => return s!"case {← var x}") "default"
      return test :: (← stmtsText c.body)).flatten
  | .doWhile b _ t => do
    let body ← stmtsText b
    return ["do"] ++ body ++ [s!"while {← valueText' t}"]
  | .while _ t b => return [s!"while {← valueText' t}"] ++ (← stmtsText b)
  | .for i _ t u b => do
    let init ← loopText i
    let test ← valueText' t
    let update ← maybe u valueText'
    return [s!"for {init}; {test}; {update}"] ++ (← stmtsText b)
  | .forOf i _ t b => return [s!"for of {← loopText i}; {← loopText t}"] ++ (← stmtsText b)
  | .forIn _ i b => return [s!"for in {← loopText i}"] ++ (← stmtsText b)
  | .if _ x y n => do
    let test ← var x
    let yes ← stmtsText y
    let no ← match n with
      | some n => pure ("else" :: (← stmtsText n))
      | none => pure []
    return [s!"if {test}"] ++ yes ++ no
  | .label b => return "label" :: (← stmtsText b)
  | .try b x h => do
    let body ← stmtsText b
    let caught ← maybe x var
    return "try" :: body ++ [s!"catch {caught}"] ++ (← stmtsText h)
end

def treeLines (f : TreeFunction) : List String := Id.run <| (do
  let params ← vars (f.params.map (·.place))
  return params :: (← stmtsText f.body) : W _).run' {}

/-! ## The trees of the original, in our form

There, what a loop goes over is the last instruction before it, and the loop knows its variable. Here the value says so itself. -/

/-- The value of a sequence is that of its last instruction. -/
def lastValue (v : Tree.Value Op Ask) : Tree.Value Op Ask := match v with
  | .sequence is _ => match is.getLast? with
    | some ⟨_, some x, _, _⟩ => .sequence is (.action (.load x))
    | _ => v
  | _ => v

mutual
partial def ourValue : Tree.Value Op Ask → Tree.Value Op Ask
  | .action a => .action a
  | .logical a l r => .logical a (ourValue l) (ourValue r)
  | .conditional a t y n => .conditional a (ourValue t) (ourValue y) (ourValue n)
  | .sequence is v => .sequence (is.map ourInstr) (ourValue v)
  | .optional o a i v => .optional o a (match ourInstr i with
      | ⟨_, x, .sequence [⟨n, some y, v@(.optional ..), _⟩] (.action (.load z)), loc⟩ => if y.id = z.id then ⟨n, x, v, loc⟩ else ourInstr i
      | i => i) (ourValue v)
partial def ourInstr (i : Tree.Instr Op Ask) : Tree.Instr Op Ask := { i with value := ourValue i.value }
end

partial def ourStmts (ss : List (Tree.Stmt Op Ask)) : List (Tree.Stmt Op Ask) := ss.map fun
  | .instr i => .instr (ourInstr i)
  | .scope s b => .scope s (ourStmts b)
  | .prunedScope s b => .prunedScope s (ourStmts b)
  | .terminal t l n loc => .terminal (match t with
    | .switch a x cs => .switch a x (cs.map fun c => { c with body := ourStmts c.body })
    | .doWhile b a t => .doWhile (ourStmts b) a (ourValue t)
    | .while a t b => .while a (ourValue t) (ourStmts b)
    | .for i a t u b => .for (lastValue (ourValue i)) a (ourValue t) (u.map ourValue) (ourStmts b)
    | .forOf i a t b => .forOf (lastValue (ourValue i)) a (lastValue (ourValue t)) (ourStmts b)
    | .forIn a i b => .forIn a (lastValue (ourValue i)) (ourStmts b)
    | .if a x y n => .if a x (ourStmts y) (n.map ourStmts)
    | .label b => .label (ourStmts b)
    | .try b x h => .try (ourStmts b) x (ourStmts h)
    | t => t) l n loc

def ourTree (f : TreeFunction) : TreeFunction := { f with body := ourStmts f.body }

/-- Every turn of a `for (x of xs)` asks the iterator, and doesn't make a new one. So `continue` goes to the test, and not to what comes before it. -/
def loopsToTest (f : Function) : Function := (f.blocks.filterMap fun b => match b.last with | .forOf init test _ _ => some (init, test) | _ => none).foldl (init := f) fun f (init, test) =>
  let back := f.blocks.filterMap fun b => match b.last with | .goto .continue x => if x = init then some b.id else none | _ => none
  let phis := (f.blocks.find? (·.id = init)).elim [] (·.phis)
  let only (p : Nat × Place → Bool) (φ : Graph.Phi) : Graph.Phi := { φ with operands := φ.operands.filter p }
  { f with blocks := f.blocks.map fun b =>
    let b := if back.contains b.id then { b with last := .goto .continue test } else b
    if b.id = init then { b with phis := b.phis.map (only fun (p, _) => !back.contains p), preds := b.preds.filter (!back.contains ·) }
    else if b.id = test then { b with preds := b.preds ++ back, phis := b.phis ++ phis.map fun φ => { φ with operands := (init, φ.place) :: (only (fun (p, _) => back.contains p) φ).operands } }
    else b }

/-! ## The passes -/

structure Count where
  inputs : Nat := 0
  same : Nat := 0
  /-- What the check says no to. -/
  refused : Nat := 0
  /-- What is different, and where. -/
  others : List (String × String) := []

abbrev Counts := Std.TreeMap String Count

/-- `check` is what the check says of our result. -/
def Counts.note (c : Counts) (pass file : String) (result : Except String Unit) (check : Except String Unit := .ok ()) : Counts :=
  let n := c.getD pass {}
  let wrong (r : Except String Unit) (why : String) := match r with | .ok _ => [] | .error e => [(why ++ e, file)]
  c.insert pass { inputs := n.inputs + 1, same := n.same + (if result.isOk then 1 else 0), refused := n.refused + (if check.isOk then 0 else 1),
                  others := wrong check "the check refuses it: " ++ wrong result "" ++ n.others }

/-- The first line that is another one. -/
def sameText : List (String × String) → List (String × String) → Except String Unit
  | (at_, a) :: as, (_, b) :: bs => if a = b then sameText as bs else .error s!"{at_}: {a}, and {b} there"
  | [], (at_, b) :: _ => .error s!"{at_}: nothing, and {b} there"
  | (at_, a) :: _, [] => .error s!"{at_}: {a}, and nothing there"
  | [], [] => .ok ()

def sameGraphs (ours theirs : TreeMap Nat Function) : Except String Unit := do
  for (n, g) in theirs.toList do
    let some f := ours[n]? | throw s!"no function {n}"
    sameText (graphText f) (graphText g)

/-- An instruction that comes from another one has its number there, and one of its own here. So these can be left out. -/
def sameTrees (ours theirs : TreeFunction) (numbers : Bool := true) : Except String Unit :=
  let text (f : TreeFunction) : List (String × String) := (treeLines f).map fun l => match l.splitOn "] " with
    | first :: rest => if first.startsWith "[" then (first ++ "]", if numbers then l else "] ".intercalate rest) else ("", l)
    | [] => ("", l)
  sameText (text ours) (text theirs)

/-- The same variables are in the same scopes, whatever numbers these have, and with the same instructions. -/
def sameScopes (s : Stage) (theirs : Function) (ours : Scopes) : Except String Unit := do
  let ranges : Std.TreeMap Nat Range := .ofList (s.scopes.map fun (c, a, b) => (c, (⟨a, b⟩ : Range)))
  let mut names : Std.TreeMap Nat Nat := {}
  let mut back : Std.TreeMap Nat Nat := {}
  for x in theirs.places do
    match (s.vars[x.id]?).bind Variable.scope, ours.of[x.id]? with
    | none, none => pure ()
    | some c, none => throw s!"{x.id} is in the scope {c} there"
    | none, some d => throw s!"{x.id} is in the scope {d}"
    | some c, some d =>
      if names.getD c d != d || back.getD d c != c then throw s!"{x.id} is in the scope {d}, and {c} there"
      names := names.insert c d
      back := back.insert d c
      let (r, q) := (ours.ranges.getD d ⟨0, 0⟩, ranges.getD c ⟨0, 0⟩)
      if r != q then throw s!"the scope of {x.id} goes from {r.first} to {r.stop}, and from {q.first} to {q.stop} there"

/-- A pass on a function and those within it. -/
def family (g : Family Nat Op Ask → Family Nat Op Ask) (s : Stage) : Except String (TreeMap Nat Function) :=
  .ok (.ofList (g (s.functions.toList.filter (·.1 = s.main) ++ s.functions.toList.filter (·.1 ≠ s.main))))

def each (g : Function → Function) : Stage → Except String (TreeMap Nat Function) := family fun fs => fs.map fun (n, f) => (n, g f)

/-- A pass on the outermost function only. -/
def outer (g : Stage → Function → Except String Function) (s : Stage) : Except String (TreeMap Nat Function) := do
  let some f := s.functions[s.main]? | throw "no function"
  return s.functions.insert s.main (← g s f)

/-- The variables that have a name, also one that a pass has given them. -/
def Stage.named (s : Stage) : Nat → Bool :=
  let names : Std.TreeSet Nat := s.vars.foldl (fun m _ v => if v.name.isSome then m.insert v.decl else m) {}
  names.contains

structure GraphPass where
  name : String
  /-- How the original calls it, and which one of several. -/
  stage : String
  nth : Nat := 0
  /-- Whether it can leave out instructions. -/
  drops : Bool := false
  run : Stage → Except String (TreeMap Nat Function)

/-- `isHook` says which functions are hooks. -/
def graphPasses (isHook : Place → Bool) : List GraphPass := [
  { name := "pruneMaybeThrows", stage := "PruneMaybeThrows", run := outer fun _ f => .ok (f.pruneMaybeThrows theirKnows.calm) },
  { name := "mergeConsecutiveBlocks", stage := "MergeConsecutiveBlocks", run := each (·.mergeConsecutiveBlocks) },
  { name := "enterSSA", stage := "SSA", run := family (Family.enterSSA Op.function) },
  { name := "eliminateRedundantPhi", stage := "EliminateRedundantPhi", run := family (Family.eliminateRedundantPhi Op.function) },
  { name := "constantPropagation", stage := "ConstantPropagation", run := family (Family.constantPropagation theirKnows Op.function) },
  { name := "deadCodeElimination", stage := "DeadCodeElimination", drops := true, run := outer fun s f => .ok (f.deadCodeElimination theirKnows.idle s.named) },
  { name := "pruneMaybeThrows, the second time", stage := "PruneMaybeThrows", nth := 1, run := outer fun _ f => .ok (f.pruneMaybeThrows theirKnows.calm) },
  { name := "rewriteInstructionKindsBasedOnReassignment", stage := "RewriteInstructionKindsBasedOnReassignment", run := outer fun s f => f.rewriteInstructionKindsBasedOnReassignment s.named },
  { name := "pruneUnusedLabelsHIR", stage := "PruneUnusedLabelsHIR", run := outer fun _ f => .ok f.pruneUnusedLabelsHIR },
  { name := "buildReactiveScopeTerminalsHIR", stage := "BuildReactiveScopeTerminalsHIR", run := outer fun s f => f.buildReactiveScopeTerminalsHIR (s.scopeTable.list f) },
  { name := "flattenReactiveLoopsHIR", stage := "FlattenReactiveLoopsHIR", run := outer fun _ f => .ok f.flattenReactiveLoopsHIR },
  { name := "flattenScopesWithHooksOrUseHIR", stage := "FlattenScopesWithHooksOrUseHIR", run := outer fun _ f => .ok (f.flattenScopesWithHooksOrUseHIR fun i => match look i with
      | .call f _ | .callMethod _ f _ => isHook f
      | _ => false) }]

def scopePasses : List (String × String × (Stage → Function → Except String Scopes)) := [
  ("alignMethodCallScopes", "AlignMethodCallScopes", fun s f => .ok (s.scopeTable.alignMethodCallScopes (·.kind = "MethodCall") f)),
  ("alignObjectMethodScopes", "AlignObjectMethodScopes", fun s f => s.scopeTable.alignObjectMethodScopes (·.kind = "ObjectMethod") (·.kind = "ObjectExpression") f),
  ("alignReactiveScopesToBlockScopesHIR", "AlignReactiveScopesToBlockScopesHIR", fun s f => s.scopeTable.alignReactiveScopesToBlockScopesHIR f),
  ("mergeOverlappingReactiveScopesHIR", "MergeOverlappingReactiveScopesHIR", fun s f =>
    .ok (s.scopeTable.mergeOverlappingReactiveScopesHIR (fun o x => o.function.isSome && (s.vars[x.id]?).any (·.type = "Primitive")) f))]

def treePasses : List (String × String × (Stage → TreeFunction → TreeFunction)) :=
  let boolean (b : String) : Op := { kind := "Primitive", shape := ["boolean", b] }
  [("pruneUnusedLabels", "PruneUnusedLabels", fun _ f => f.pruneUnusedLabels),
   ("propagateEarlyReturns", "PropagateEarlyReturns", fun _ f => f.propagateEarlyReturns { ask := .truth, yes := boolean "true", no := boolean "false" }),
   ("pruneUnusedLValues", "PruneUnusedLValues", fun s f => f.pruneUnusedLValues s.named),
   ("extractScopeDeclarationsFromDestructuring", "ExtractScopeDeclarationsFromDestructuring", fun _ f => (f.extractScopeDeclarationsFromDestructuring (·.kind = "Destructure") f.nextVariable).1),
   ("stabilizeBlockIds", "StabilizeBlockIds", fun _ f => f.stabilizeBlockIds)]

/-- What the check says of two graphs. -/
def checked (drops : Bool) (before after : TreeMap Nat Function) : Except String Unit := do
  for (n, f) in before.toList do
    let some g := after[n]? | throw s!"no function {n}"
    if !Graph.agrees theirKnows drops f g then throw s!"function {n}"

def flow (isHook : Option (Place → Bool)) (file : String) (stages : List Stage) (c : Counts) : Counts := Id.run do
  let mut c := c
  let pairs (name : String) : List (Stage × Stage) := (stages.zip stages.tail).filter (·.2.name == name)
  for p in graphPasses (isHook.getD fun _ => false) do
    if isHook.isNone && p.name = "flattenScopesWithHooksOrUseHIR" then continue
    let some (before, after) := (pairs p.stage)[p.nth]? | continue
    let ours := p.run before
    c := c.note p.name file (do sameGraphs (← ours) after.functions) (do checked p.drops before.functions (← ours))
  for (name, stage, run) in scopePasses do
    let some (before, after) := (pairs stage)[0]? | continue
    let (some f, some theirs) := (before.functions[before.main]?, after.functions[after.main]?) | continue
    c := c.note name file do sameScopes after theirs (← run before f)
  if let some (before, after) := (pairs "BuildReactiveFunction")[0]? then if let (some f, some theirs) := (before.functions[before.main]?, after.tree) then
    let f := loopsToTest f
    let ours := f.buildReactiveFunction before.named
    c := c.note "buildReactiveFunction" file (do sameTrees (← ours) (ourTree theirs)) (do if !Tree.agreesWith theirKnows f (← ours) then throw "the tree")
  for (name, stage, run) in treePasses do
    let some (before, after) := (pairs stage)[0]? | continue
    let (some f, some theirs) := (before.tree, after.tree) | continue
    let f := ourTree f
    let ours := run before f
    c := c.note name file (sameTrees ours (ourTree theirs) (numbers := name ≠ "extractScopeDeclarationsFromDestructuring")) (if Tree.agrees theirKnows f ours then .ok () else .error "the tree")
  return c

end Tests.Original
