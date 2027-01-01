import Run.Test262
import ReactCompiler.Code.Compile
import ReactCompiler.Code.Meaning

/-!
# Runs of a source, as it is and as graphs

What an instruction means is a part of what has to be trusted until `lower` is tied to the machine (spec 002 FR3). So whole scripts run four times: as lean-web runs their source, with their
functions as graphs, as the text that comes out when these graphs are made trees and printed, and with what the compiler makes of their functions. All four have to print the same.
-/

namespace Tests

open Facts.Memory (World world)
open Ecma Ecma.Machine Facts.Syntax
open ReactCompiler ReactCompiler.Code
open Facts (Source)

abbrev profile : EcmaEngine.Profile := .test262
abbrev M : Model := Run.Test262.M profile
abbrev H : HostOps M := Run.TestHost M

/-- ES2026 with Annex B, the algorithms of the instructions, and the host of test262. Nothing stands for the steps of an algorithm. -/
def machine? : Except String Machine.Program :=
  match Notation.Program.link [Ecma.Gen.Es2026.AnnexB.program, Steps.program, Host.Test.program] with
  | .ok p => .ok (Ecma.lower p EcmaParse.Es2026.AnnexB.edition.ops).plain
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"

/-- Where a run ended, for messages. -/
def place (c : Config M H) : String := ", ".intercalate ((c.frames.take 4).map fun
  | .alg a pc _ _ => s!"{Name.toString a} {pc}"
  | .resumed .. => "a context")

/-- How many steps a run can take. -/
def budget : Nat := 30000000

/-- The run goes on by itself until it ends, or `until_` holds. -/
partial def goes (P : Machine.Program) (until_ : Config M H → Bool) (c : Config M H) : Except String (Config M H ⊕ (Value M × Config M H)) :=
  if c.steps > budget then .error s!"no end at {place c}" else
  if until_ c then .ok (.inl c) else match Machine.step P H c with
  | .next c => goes P until_ c
  | .done v c => .ok (.inr (v, c))
  | .needs c _ => .error s!"waits at {place c}"
  | .stop why c => .error s!"stops at {place c}: {(Run.Test262.stopped why).2}"

structure Ready where
  P : Machine.Program
  context : Value M
  config : Config M H

/-- A new realm. -/
def ready : Except String Ready := do
  let P ← machine?
  match Machine.start P H n%"TestHost.NewRealm" [] {} with
  | .error why => .error s!"no realm: {(Run.Test262.stopped why).2}"
  | .ok c => match ← goes P (fun _ => false) c with
    | .inr (.completion _ v _, c) | .inr (v, c) => return { P, context := v, config := c }
    | .inl _ => .error "no realm"

/-- The script is about to be read. -/
def Ready.start (r : Ready) (source : Source) : Except String (Config M H) :=
  match activate r.P n%"TestHost.RunScript" [r.context, .text (M.strOfUnits source), .str (M.strLit u%"script.js")] r.config.store with
  | .ok (f, σ) => .ok { r.config with frames := [f], store := σ }
  | .error _ => .error "no script"

/-- What one sees of a run: what it printed, and how it ended. -/
structure Result where
  printed : List String
  ended : String
deriving BEq, Repr

def describe (σ : M.Store) (v : Value M) : String := match v with
  | .completion t v _ => if Nat.beq t n%"throw" then (let (n, m) := Host.Test.describe σ v; s!"throws {n} {m}") else "ends"
  | .list _ => "no script"
  | _ => "ends"

def result (v : Value M) (w : World M H) : Result := { printed := Host.Test.printed w.host.ledger, ended := describe w.store v }

def Ready.asIs (r : Ready) (source : Source) : Except String Result := do
  match ← goes r.P (fun _ => false) (← r.start source) with
  | .inr (v, c) => return result v (world c)
  | .inl _ => .error "no end"

/-! ## With functions as graphs -/

def isIn (alg : Name) (c : Config M H) : Bool := c.frames.any fun | .alg a _ _ _ => Nat.beq a alg | _ => false

/-- The function object that the script has under a name. -/
def globalFunction? (c : Config M H) (context : Value M) (name : String) : Option Ref := do
  let .record cx := context | none
  let .record realm := M.field c.store cx n%"Realm" | none
  let .obj g := M.field c.store realm n%"GlobalObject" | none
  let .data ⟨.obj f, _⟩ _ _ _ ← M.prop c.store g (.str (M.strLit (.ofString name))) | none
  return f

/-- The same function object for a graph: `React.Function` makes one of these. -/
def asGraph (c : Config M H) (f : Ref) (fn : Fn) (g : Graph.Function Op Ask) : Config M H :=
  let code : Called M := { fn, count := (g.params.filter (!·.rest)).length, rest := g.params.any (·.rest), captured := [] }
  let set (σ : M.Store) (slot : Name) (v : Value M) := M.setField σ f slot v
  let σ := set c.store n%"ECMAScriptCode" code.code
  let σ := set σ n%"SourceText" (.enum n%"hidden")
  let σ := set σ n%"FormalParameters" (.enum n%"hidden")
  { c with store := set σ n%"Environment" (.enum n%"hidden") }

/-- After so many steps, and at its end, the run looks whether what belonged to a function of the program alone still does. `running` doesn't ask that, and `Setting.meaning` does. -/
def lookEvery : Nat := 50000

/-- Whether all of these are still there. -/
def isKept (before now : List Ref) : Bool := before.all (Std.HashSet.ofList now).contains

/-- What belongs to functions of the program alone. -/
def owned {P : Machine.Program} {F : ReactCompiler.Form (running M P H)} (c : Conf F) : List Ref :=
  let σ : M.Store := match c.now with | .instr (g : Config M H) => g.store | .function _ _ (w : World M H) => w.store
  (List.range σ.size).filter (isOwn σ)

/-- The run of whoever uses the functions. -/
partial def steps {P : Machine.Program} {F : ReactCompiler.Form (running M P H)} (P' : ReactCompiler.Program F) (c : Conf F) (n : Nat := 0) (own : List Ref := []) :
    Except String (End (Value M) × World M H) :=
  if n > budget then .error (match c.now with | .instr g => s!"no end at {place g}" | .function f _ _ => s!"no end in function {@toString Nat _ f}") else
  let next := ReactCompiler.step P' c
  let looks := n % lookEvery == 0 || next matches .ended ..
  let now := if looks then owned c else own
  if looks && !isKept own now then .error "something doesn't belong to a function any more" else
  match next with
  | .next c => steps P' c (n + 1) now
  | .ended e w => .ok (e, w)
  | .needs g _ => .error s!"waits at {place g}"
  | .stopped => .error (match c.now with
    | .instr g => s!"stops at {place g}"
    | .function f _ _ => s!"stops in function {@toString Nat _ f}")

def read (source : Source) : Except String Script := do
  let tree ← (parseScript source).mapError reprStr
  viewOf source tree

/-- The functions of a script by their names, as graphs, or why there is none. -/
def graphs (script : Script) : List (String × Except String Lowered) := Id.run do
  let mut first := 0
  let mut all := []
  for s in script do
    if let .func f := s then
      let l := lower f false .global (strict := Lower.hasUseStrict script) (first := first)
      if let .ok l := l then first := first + l.functions.length
      all := all ++ [(f.name.getD "", l)]
  return all

/-- The graphs of a function as trees, and the tree as text. -/
def again (name : String) (l : Lowered) : Except String Func := do
  let trees ← l.functions.mapM fun (fn, g) => return (fn, (← g.buildReactiveFunction fun x => l.names.any (·.1 == x)).pruneUnusedLabels)
  codegen trees l.main l.names l.variables l.shape (some name)

/-- A script that has these two functions stands for React itself, and its components can remember something. -/
def tools : Memo.Tools := { cache := "_c", changed := "_changed" }

def hasTools (script : Script) : Bool := [tools.cache, tools.changed].all fun x => script.any fun | .func f => f.name == some x | _ => false

/-- The functions of React in such a script. -/
def react (x : String) : Global :=
  if ["jsx", "jsxs"].contains x then .importSpecifier x "react/jsx-runtime" x else if Entry.isHookName x && ["useState", "useRef", "useEffect", "useMemo", "useCallback"].contains x then .importSpecifier x "react" x
  else .global x

/-- What the compiler makes of the functions of a script, all passes included, with their names. -/
def compile (script : Script) : List (String × Except String Written) :=
  let isReact := hasTools script
  let callers := Callers.of script
  let remembers := callers.whoRemembers tools
  script.filterMap fun
    | .func f => f.name.map fun x =>
      let t : Top := { func := f, isExpr := false, name := f.name }
      (x, (compileFunction (if isReact then react else .global) (Lower.hasUseStrict script) t (if isReact then remembers t else .error "")).mapError ReactCompiler.Refusal.reasons)
    | _ => none

def compiled (script : Script) : List (String × Func) := (compile script).filterMap fun (x, f) => f.toOption.map fun w => (x, w.text)

/-- How many blocks each function remembers, when it does. -/
def remembered (script : Script) : List (String × Nat) := (compile script).filterMap fun (x, f) => match f with
  | .ok { verdict := .remembers n, .. } => some (x, n)
  | _ => none

/-- The script with other functions in the place of some. -/
def withFunctions (script : Script) (fs : List (String × Func)) : Script := script.map fun
  | .func f => .func ((f.name.bind fun x => fs.lookup x).getD f)
  | s => s

/-- An empty function, where there is no other one. No run comes there. -/
def noFunction : Graph.Function Op Ask := { entry := 0, blocks := [] }

/-- The run of the script, where the functions in `only` are graphs. -/
def Ready.withGraphs (r : Ready) (source : Source) (fs : List (String × Lowered)) : Except String Result := do
  -- The functions are there when the script begins to run.
  let c ← r.start source
  let .inl c ← goes r.P (isIn n%"GlobalDeclarationInstantiation") c | .error "the script has no declarations"
  let .inl c ← goes r.P (!isIn n%"GlobalDeclarationInstantiation" ·) c | .error "the script ends"
  let mut c := c
  for (name, l) in fs do
    let some f := globalFunction? c r.context name | .error s!"no function {name}"
    let some g := l.functions.lookup l.main | .error "no graph"
    c := asGraph c f l.main g
  let all : Std.HashMap Fn (Graph.Function Op Ask) := .ofList (fs.flatMap (·.2.functions))
  let P' : ReactCompiler.Program (Graph.form (running M r.P H)) := fun f => all.getD f noFunction
  let (e, w) ← steps P' ⟨.instr c, []⟩
  match e with
  | .value v => return result v w
  | .thrown v => return { result v w with ended := "throws" }

end Tests
