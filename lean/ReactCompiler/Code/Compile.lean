import Facts.Syntax.Print
import Facts.Syntax.Read
import ReactCompiler.Code.Again
import ReactCompiler.Code.Known
import ReactCompiler.Flow.BuildReactiveFunction
import ReactCompiler.Flow.ConstantPropagation
import ReactCompiler.Flow.DeadCodeElimination
import ReactCompiler.Flow.EliminateRedundantPhi
import ReactCompiler.Flow.EnterSSA
import ReactCompiler.Flow.MergeConsecutiveBlocks
import ReactCompiler.Flow.PruneMaybeThrows
import ReactCompiler.Flow.PruneUnusedLabels
import ReactCompiler.Flow.PruneUnusedLabelsHIR

/-!
# From a module to a module

All passes that there are, one after the other. After each of them the check of `Flow` compares the function with the one before, and when it says no, the function goes on as it was. So a
mistake in a pass costs something, and is never a wrong output.

No blocks are chosen yet, so what comes out does the same as what went in, and remembers nothing. The two ends, `lower` and `codegen`, have no theorem yet (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Facts.Syntax

/-- The instructions without what they do. The passes that run here only look at what `facts` says of them. -/
@[reducible] def noMeaning : Meaning where
  Op := Op
  Value := Unit
  World := Unit
  Going := Unit
  Choice := Unit
  Fn := Fn
  Ask := Ask
  answer _ _ := true
  undefined := ()
  parts _ := []
  start _ _ _ := ()
  step _ := .stops
  back _ _ _ := ()

/-- The same as `Setting.known`. -/
def facts : Known noMeaning where
  Const := Primitive
  value _ := ()
  undefined := .undefined
  gives := Op.gives?
  idle := Op.isIdle
  calm := Op.isIdle
  answer := Ask.known
  turns := Op.turn
  literal p := some (.primitive p)

/-- The function that an instruction makes. -/
def Op.nested : Op → Option Fn
  | .function f _ | .objectMethod f _ => some f
  | _ => none

/-- A function with those within it. -/
abbrev Functions := Family Fn Op Ask

/-- The passes on graphs, in the order of `Pipeline.ts`, and whether one can leave out instructions. `named` says which variables have a name in the source. -/
def graphPasses (named : Nat → Bool) : List (Bool × (Functions → Functions)) :=
  let each (g : Graph.Function Op Ask → Graph.Function Op Ask) (fs : Functions) : Functions := fs.map fun (f, x) => (f, g x)
  [(false, each (·.pruneMaybeThrows facts.calm)),
    (false, each (·.mergeConsecutiveBlocks)),
    (false, Family.enterSSA Op.nested),
    (false, Family.eliminateRedundantPhi Op.nested),
    (false, Family.constantPropagation facts Op.nested),
    (true, each (·.deadCodeElimination facts.idle named)),
    (false, each (·.pruneMaybeThrows facts.calm)),
    (false, each (·.pruneUnusedLabelsHIR))]

/-- What the graphs of a function become. -/
def optimize (named : Nat → Bool) (fs : Functions) : Functions := (graphPasses named).foldl (init := fs) fun fs (drops, run) =>
  let new := run fs
  fs.map fun (f, old) => (f, Graph.checked facts drops old ((new.lookup f).getD old))

/-- The graphs as trees. -/
def trees (named : Nat → Bool) (fs : Functions) : Except String (List (Fn × Tree.Function Op Ask)) := fs.mapM fun (f, g) => do
  let t ← g.buildReactiveFunction named
  unless Tree.agreesWith facts g t do throw "a graph that is no tree"
  let t' := t.pruneUnusedLabels
  return (f, if Tree.agrees facts t t' then t' else t)

/-- The function that a text is, with the text of a function that was printed. -/
def readFunc (strict : Bool) (f : Func) : Except String Func := do
  let src := Facts.Syntax.print ((if strict then [.directive (Facts.Source.ofString "\"use strict\"")] else []) ++ [.expr (.func f)])
  let tree ← (parseScript src).mapError reprStr
  match (← viewOf src tree).getLast? with
  | some (.expr (.func f)) => return f
  | _ => throw "another statement"

/-- The function that the text of a new one is, when it says the same as the graphs that it was made from. -/
def comesBack (outside : String → Global) (strict : Bool) (isExpr : Bool) (fs : Functions) (main : Fn) (shape : FunctionShape) (new : Func) : Except String Func := do
  let new ← (readFunc strict new).mapError ("what comes out can't be read again: " ++ ·)
  let l ← (lower new isExpr outside (strict := strict)).mapError ("what comes out can't be read again: " ++ ·)
  unless l.shape == shape do throw "what comes out has another name, or takes its arguments otherwise"
  let old := main :: functionsIn fs 100 main
  let again := l.main :: functionsIn l.functions 100 l.main
  unless old.length == again.length do throw "what comes out has other functions"
  let map := .ofList (again.zip old)
  for (f, g) in old.zip again do
    match fs.lookup f, l.functions.lookup g with
    | some f, some g => (Graph.agreesApart facts f (renumber map g)).mapError ("what comes out says something else, " ++ ·)
    | _, _ => throw "what comes out has other functions"
  return new

/-- What came of a function. -/
inductive Verdict where
  /-- It does the same as before. -/
  | exact
  /-- It is as it was. -/
  | alone (why : String)
deriving Repr

/-- The new function. -/
def compileFunction (outside : String → Global) (strict : Bool) (t : Top) : Except String Func := do
  let l ← lower t.func t.isExpr outside (strict := strict)
  let named (x : Nat) := l.names.any (·.1 == x)
  -- The function itself comes first, since the passes that rename variables go from the outside to the inside.
  let fs := optimize named (l.functions.filter (·.1 == l.main) ++ l.functions.filter (·.1 != l.main))
  let ts ← trees named fs
  let write (isShort : Bool) : Except String Func := codegen ts l.main l.names l.variables l.shape t.func.name isShort >>= comesBack outside strict t.isExpr fs l.main l.shape
  write true <|> write false

/-- A module in which the functions that `mode` wants are compiled, and what came of each. -/
def compileModule (mode : Mode) (isModule : Bool) (script : Script) : Script × List (String × Verdict) :=
  let outside := Entry.outside script
  let strict := isModule || Lower.hasUseStrict script
  let compile (t : Top) : StateM (List (String × Verdict)) Func := do
    if !Entry.isWanted mode outside t then return t.func
    let name := t.name.getD "a function without a name"
    match compileFunction outside strict t with
    | .ok f => modify ((name, .exact) :: ·); return f
    | .error why => modify ((name, .alone why) :: ·); return t.func
  let (out, said) := (eachTop compile script).run []
  (out, said.reverse)

/-- A text as a module, or as a script when it is none, and whether it's a module. -/
def readText (src : Facts.Source) : Except String (Bool × Script) := match parseModule src with
  | .ok tree => (viewOf src tree).map (true, ·)
  | .error e => match parseScript src with
    | .ok tree => (viewOf src tree).map (false, ·)
    | .error _ => .error (reprStr e)

/-- A module or a script as text, and what it becomes. What was printed is read again, and has to be the module that was meant. -/
def compileText (mode : Mode) (source : String) : Except String (String × List (String × Verdict)) := do
  let (isModule, script) ← readText (Facts.Source.ofString source)
  let (out, said) := compileModule mode isModule script
  let text := Facts.Syntax.print out
  if (readText text).toOption == some (isModule, out) then return (Facts.Source.toText text, said)
  return (source, said.map fun (x, _) => (x, .alone "the module that comes out can't be read again"))

end ReactCompiler.Code
