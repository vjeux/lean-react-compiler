import Facts.Syntax.Print
import Facts.Syntax.Read
import ReactCompiler.Code.Again
import ReactCompiler.Compile

/-!
# From a module to a module

`lower` makes each function a graph, `ReactCompiler/Compile.lean` takes the graphs to trees with the blocks that they remember, and `codegen` writes the text. Then the text is read again, and its
graph and tree are two more versions of the function. So what `Compiled.safe` says holds of the trees of the text. When a check says no, the function goes on without blocks, or stays as it was: a
mistake in a pass costs something, and is never a wrong output.

What is left to trust is that a graph from `lower` does what its text does, also where a block is remembered (`Code/Memo.lean`, spec 002 FR3).
-/

namespace ReactCompiler.Code

open Facts.Syntax

/-! ## One function -/

/-- A function of the source as graphs. -/
structure Given where
  outside : String → Global
  strict : Bool
  top : Top
  lowered : Lowered
  /-- The outermost one first, since the passes that rename variables go from the outside to the inside. -/
  graphs : Graphs

def Given.named (g : Given) (x : Nat) : Bool := (g.lowered.names.lookup x).isSome

def read (outside : String → Global) (strict : Bool) (first : Fn) (top : Top) : Except String Given := do
  let l ← lower top.func top.isExpr outside (strict := strict) (first := first)
  let kind := (Entry.kind outside top).getD .other
  let (main, others) := l.functions.partition (·.1 == l.main)
  return { outside, strict, top, lowered := l, graphs := main.map (fun (n, f) => (n, { f with kind })) ++ others }

/-- What becomes a text: all versions of the functions so far, and the last ones. -/
structure Ready where
  passed : Passed
  remembering : Remembering

def Ready.trees (r : Ready) (main : Fn) : List (Fn × Tree.Function Op Ask) := r.passed.trees.map fun (n, t) => (n, if n == main then r.remembering.tree else t)

/-- The trees as text. -/
def Given.write (g : Given) (trees : List (Fn × Tree.Function Op Ask)) (isShort : Bool) (tools : Option Memo.Tools) : Except String Func :=
  let l := g.lowered
  codegen trees l.main l.names l.variables l.shape g.top.func.name isShort tools

/-- Without the regions that were given up and for which `p` holds. What is in them stays. -/
partial def without (p : Nat → Bool) (ss : List (Tree.Stmt Op Ask)) : List (Tree.Stmt Op Ask) := ss.flatMap fun
  | .prunedScope s body => if p s.id then without p body else [.prunedScope s (without p body)]
  | .scope s body => [.scope s (without p body)]
  | .terminal t l n loc => [.terminal (Id.run (Choose.inside (fun _ => pure ()) (fun _ => pure ()) (fun b => pure (without p b)) t)) l n loc]
  | s => [s]

/-- After all passes, with as many blocks as the check accepts and a text can have, or with none. Of the regions that were given up only those are left that the check needs: each of them costs the
text something, since nothing goes over its borders. A function with a mistake doesn't come through (spec 002 FR6). -/
def Given.pass (g : Given) (tools : Option Memo.Tools) (allowed : Nat → Bool := fun _ => true) : Except Refusal Ready := do
  let main := g.lowered.main
  let treeOf (p : Passed) : Tree.Function Op Ask := (p.trees.lookup main).getD { body := [] }
  let some tools := tools | do
    let p ← passes {} (g.lowered.names.lookup ·) g.graphs
    unless p.mistakes.isEmpty do throw p.mistakes
    return { passed := p, remembering := forget g.named p.look p.role (treeOf p) }
  let (p, r) ← chosen {} (g.lowered.names.lookup ·) g.graphs fun p =>
    let fits (t : Tree.Function Op Ask) : Bool := (g.write (p.trees.map fun (n, u) => (n, if n == main then { t with body := without (fun _ => true) t.body } else u)) true (some tools)).isOk
    -- what has a mistake stays as it is, so nothing is looked for
    if p.mistakes.isEmpty then remember g.named p.look p.role (treeOf p) fits allowed else { versions := [], tree := treeOf p, guide := { has := fun _ => [], holds := fun _ => [], home := fun _ => none }, blocks := [] }
  unless p.mistakes.isEmpty do throw p.mistakes
  let fine (body : List (Tree.Stmt Op Ask)) : Bool := let t := { r.tree with body }; Blocks.check p.role (Blocks.propose p.role t) t
  let none_ := without (fun _ => true) r.tree.body
  let body := if fine none_ then none_ else ((Choose.scopesIn r.tree.body).map (·.id)).foldl (init := r.tree.body) fun body k =>
    let fewer := without (· == k) body
    if fine fewer then fewer else body
  return { passed := p, remembering := { r with tree := { r.tree with body } } }

/-- Only as trees. -/
def Given.plain (g : Given) : Except String Ready := do
  let trees ← g.graphs.mapM fun (n, f) => return (n, ← f.buildReactiveFunction g.named)
  let some t := trees.lookup g.lowered.main | throw "there is no function"
  let role : Action Op → Rules.Role := fun _ => .computes
  return {
    passed := { versions := trees.map fun (n, t) => (n, [.tree "buildReactiveFunction" t]), trees, look := fun _ => default, types := default, role }
    remembering := { versions := [], tree := t, guide := Blocks.propose role t, blocks := [] } }

/-- The function that a text is, with the text of a function that was printed. -/
def readFunc (strict : Bool) (f : Func) : Except String Func := do
  let src := Facts.Syntax.print ((if strict then [.directive (Facts.Source.ofString "\"use strict\"")] else []) ++ [.expr (.func f)])
  let tree ← (parseScript src).mapError reprStr
  match (← viewOf src tree).getLast? with
  | some (.expr (.func f)) => return f
  | _ => throw "another statement"

/-- The text of a new function, and the functions as the passes and the way to this text and back have left them, if it says what the trees say. Nothing is taken for granted of `new`. -/
def Given.accept (g : Given) (r : Ready) (new : Func) (tools : Option Memo.Tools) : Except String (Func × Compiled) := do
  let main := g.lowered.main
  let trees := r.trees main
  let text := Memo.strip new
  let said ← (readFunc g.strict text).mapError ("what comes out can't be read again: " ++ ·)
  let new ← if new == text then pure said else if said == text then pure new else throw "what comes out is read as something else"
  -- The text as graphs and trees. Its variables have numbers that nobody else has.
  let free := trees.foldl (fun n (_, t) => max n t.nextVariable) (Passes.next g.graphs)
  let l ← (lower new g.top.isExpr g.outside (strict := g.strict) (place := free) (memo := tools)).mapError ("what comes out can't be read again: " ++ ·)
  unless l.shape == g.lowered.shape do throw "what comes out has another name, or takes its arguments otherwise"
  let treeOf (f : Graph.Function Op Ask) := f.buildReactiveFunction fun x => (l.names.lookup x).isSome
  let old := functionsIn trees 100 main
  let again := functionsIn (← l.functions.mapM fun (n, f) => return (n, ← treeOf f)) 100 l.main
  unless old.length == again.length do throw "what comes out has other functions"
  let map := .ofList (again.zip old)
  let read ← l.functions.filterMapM fun (n, f) => match map[n]? with
    | some n => do let f := renumber map f; return some (n, f, ← treeOf f)
    | none => return none
  let both := bothOf (old.filterMap (trees.lookup ·)) (old.filterMap fun n => (read.lookup n).map (·.2))
  let role := rolesAgain r.passed.role free both
  for (n, f, _) in read do
    let some t := trees.lookup n | throw "there is no function"
    unless Tree.agreesApart knows t f role do throw s!"what comes out says something else, {Tree.whyApart knows t f}"
  let versions (n : Fn) : List (Version Op Ask) := match read.lookup n with
    | some (f, t) => [.again f, .tree "the text" t]
    | none => []
  let some (_, tree) := read.lookup main | throw "there is no function"
  let passed := { r.passed with role, versions := r.passed.versions.map fun (n, vs) => (n, if n == main then vs else vs ++ versions n) }
  let (marked, guide) := Blocks.withMarks role tree
  let compiled ← (Code.accept g.graphs passed main { r.remembering with versions := r.remembering.versions ++ versions main ++ [.tree "what React has got" marked], tree := marked, guide }).mapError Refusal.reasons
  return (said, compiled)


/-- What came of a function. -/
inductive Verdict where
  /-- It remembers this many blocks. -/
  | remembers (blocks : Nat)
  /-- It does the same as before. `why` says why it remembers nothing. -/
  | exact (why : Option String := none)
  /-- It is as it was. -/
  | alone (why : String)
  /-- It is as it was, since it has a mistake. -/
  | wrong (said : Refusal)
deriving Repr

/-- A new function. -/
structure Written where
  text : Func
  compiled : Compiled
  verdict : Verdict
  /-- The numbers of the blocks that it remembers. -/
  blocks : List Nat := []

/-- Compiles one function. With `tools` it can remember blocks, or there is a reason why not. `first` is a number that no function has. Only blocks with an `allowed` number are remembered. -/
def compileFunction (outside : String → Global) (strict : Bool) (t : Top) (tools : Except String Memo.Tools := .error "") (first : Fn := 0) (allowed : Nat → Bool := fun _ => true) :
    Except Refusal Written := do
  let g ← read outside strict first t
  let write (r : Ready) (tools : Option Memo.Tools) : Except String (Func × Compiled) :=
    let trees := r.trees g.lowered.main
    (g.write trees true tools >>= (g.accept r · tools)) <|> (g.write trees false tools >>= (g.accept r · tools))
  let passed := g.pass tools.toOption allowed
  if let .error why := passed then if why.isMistake then throw why
  let remembered : Except String Written := do
    let tools ← tools
    let r ← passed.mapError Refusal.reasons
    if r.remembering.blocks.isEmpty then throw "there is no block that it can remember"
    let (text, compiled) ← write r (some tools)
    return { text, compiled, verdict := .remembers r.remembering.blocks.length, blocks := r.remembering.blocks }
  match remembered with
  | .ok w => return w
  | .error why =>
    let (text, compiled) ← ((g.pass none).mapError Refusal.reasons >>= (write · none)) <|> (g.plain >>= (write · none))
    return { text, compiled, verdict := .exact (if why.isEmpty then none else some why) }

/-! ## A module -/

/-- All names in a module. -/
def namesIn (script : Script) : Std.HashSet String := (((script.mapM (Scopes.namesVisit ()).stmt).run {}).2)

/-- Which functions of a module can remember something: `tools`, or why not. React gives the caches, and what its hooks keep, in the order in which a render asks for them. So a function that
asks for a cache has to be called by React or as a hook, and whoever calls one that has hooks and doesn't say so has to call it in every render. -/
structure Callers where
  called : Std.HashSet String
  hidden : Std.HashSet String

def Callers.of (script : Script) : Callers := { called := Entry.calledIn script, hidden := Entry.hiddenHooks script (topsOf script) }

def Callers.whoRemembers (c : Callers) (tools : Memo.Tools) (t : Top) : Except String Memo.Tools :=
  if t.name.any fun x => c.called.contains x && !Entry.isHookName x then .error "it's called like a function, and isn't a hook by its name"
  else match (Entry.callsOf t.func).find? c.hidden.contains with
    | some x => .error s!"it calls a function that has hooks, and that isn't a hook by its name: {x}"
    | none => .ok tools

/-- What came of a module. -/
structure Outcome where
  out : Script
  /-- What came of each function, by its name. -/
  said : List (String × Verdict) := []
  /-- The functions that were compiled. No two have the same number. -/
  compiled : List Compiled := []

/-- How many numbers each function at the top of a module has for itself and those within it. So all can be compiled at the same time. -/
def room : Nat := 1000000

/-- A module in which the functions that `mode` wants are compiled. -/
def compileModule (mode : Mode) (isModule : Bool) (script : Script) : Outcome :=
  let strict := isModule || Lower.hasUseStrict script
  let names := Entry.Outside.of script
  let outside := names.find
  let taken := namesIn script
  let fresh (x : String) : String := ((x :: (List.range 100).map fun i => s!"{x}{i}").find? (!taken.contains ·)).getD x
  let tools : Memo.Tools := { cache := fresh "_c", changed := fresh "_changed" }
  let callers := Callers.of script
  let remembers := callers.whoRemembers tools
  let results := (topsOf script).zipIdx.map fun (t, i) => Task.spawn fun _ =>
    if !Entry.isWanted mode outside t then none else some <| do
      let w ← compileFunction outside strict t (if isModule then remembers t else .error "") (i * room)
      unless w.compiled.functions.all fun (f, _) => i * room ≤ f && f < (i + 1) * room do throw (Refusal.broken "there are too many functions in it")
      return w
  -- `eachTop` meets them in the same order
  let put (t : Top) : StateM (List (Task (Option (Except Refusal Written))) × Outcome) Func := do
    let (r :: rest, o) ← get | return t.func
    let name := t.name.getD "a function without a name"
    let (o, f) := match r.get with
      | none => (o, t.func)
      | some (.ok w) => ({ o with said := (name, w.verdict) :: o.said, compiled := w.compiled :: o.compiled }, w.text)
      | some (.error why) => ({ o with said := (name, if why.isMistake then .wrong why else .alone why.reasons) :: o.said }, t.func)
    set (rest, o)
    return f
  let (out, _, o) := (eachTop put script).run (results, { out := [] })
  let out := if o.said.any fun (_, v) => v matches .remembers _ then
      let (ds, ss) := out.span (· matches .directive _)
      ds ++ tools.import_ :: ss ++ [tools.declaration]
    else out
  { out, said := o.said.reverse, compiled := o.compiled.reverse }

/-- A text as a module, or as a script when it is none, and whether it's a module. -/
def readText (src : Facts.Source) : Except String (Bool × Script) := match parseModule src with
  | .ok tree => (viewOf src tree).map (true, ·)
  | .error e => match parseScript src with
    | .ok tree => (viewOf src tree).map (false, ·)
    | .error _ => .error (reprStr e)

/-- A module or a script as text, and what it becomes. What was printed is read again, and has to be the module that was meant. -/
def compileText (mode : Mode) (source : String) : Except String (String × List (String × Verdict)) := do
  let (isModule, script) ← readText (Facts.Source.ofString source)
  let o := compileModule mode isModule script
  let text := Facts.Syntax.print o.out
  if (readText text).toOption == some (isModule, o.out) then return (Facts.Source.toText text, o.said)
  return (source, o.said.map fun (x, _) => (x, .alone "the module that comes out can't be read again"))

end ReactCompiler.Code
