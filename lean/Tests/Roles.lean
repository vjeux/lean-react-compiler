import Facts.Changed
import ReactCompiler.Compile
import Tests.Random

/-!
# Whether the roles are right

The Rules of React are asked of a program about what each of its instructions is (`ReactCompiler.Rules.Role`), and that is written down by hand (`Look.role`). A role that isn't so makes the rules
false for each program with such an instruction, and then no theorem says anything about it. Nobody would notice. So this runs scripts with their functions as graphs, and compares what each
instruction has done with what its role says of it.
-/

namespace Tests.Roles

open Ecma Ecma.Machine
open Facts.Memory (World Holds cellAt)
open ReactCompiler ReactCompiler.Code ReactCompiler.Rules

/-- An instruction that is running. -/
structure Running where
  action : Action Op
  role : Role
  args : List (Value M)
  world : World M H
  /-- It has come to code of the program, such as a getter. -/
  calls : Bool := false

/-- Whether a function of the program is running on top: one that has a text, or is a graph. -/
def isCode (σ : M.Store) (contexts : List Ref) : Bool := match contexts with
  | cx :: _ => match M.field σ cx n%"Function" with
    | .obj f => match M.field σ f n%"ECMAScriptCode" with
      | .absent => false
      | _ => true
    | _ => false
  | [] => false

/-- Which of the objects that were there are others now, but for those for which `good` holds: the first one. -/
def changedBut (σ τ : M.Store) (good : Ref → Bool) : Option Ref :=
  let fine (n : Nat) : Bool := Facts.Exact.changed σ τ fun r => Nat.ble n r || good r
  if fine σ.size then none else some (search fine 0 σ.size 64)
where
  /-- `fine` holds of the first number, and not of the second one. -/
  search (fine : Nat → Bool) (a b : Nat) : Nat → Nat
    | 0 => a
    | n + 1 => if b ≤ a + 1 then a else let m := (a + b) / 2; if fine m then search fine m b n else search fine a m n

def isNew (w : World M H) (r : Ref) : Bool := Nat.ble w.store.size r

/-- What its role says that isn't so, now that it has ended. -/
def faults (i : Running) (e : End (Value M)) (w : World M H) : List String :=
  let value : List Ref := match e with | .value v => Holds.refs v | .thrown _ => []
  let kind (r : Ref) : String := ((M.kind w.store r).map Name.toString).getD "nothing"
  let changed := match i.role with
    | .calls | .hook | .lends => none
    | .stores => (changedBut i.world.store w.store (Holds.refs (i.args.take 1)).contains).map fun r => s!"changes something else than its first operand, a {kind r}"
    | _ => (changedBut i.world.store w.store fun _ => false).map fun r => s!"changes something, a {kind r}"
  let gives := match i.role with
    | .computes => value.head?.map fun r => s!"gives an object, a {kind r}"
    | .makes | .closes | .captures => (value.find? (!isNew i.world ·)).map fun r => s!"gives something that was there, a {kind r}"
    | .reads => (value.find? (isNew i.world ·)).map fun r => s!"gives something new, a {kind r}"
    | _ => none
  let holds := match i.role, e with
    | .closes, .value (.obj f) =>
      let inside : List Ref := ((cellAt w.store f).map Holds.refs).getD []
      (((Holds.refs i.args).find? (!inside.contains ·)).map fun r => s!"doesn't have what it captured, a {kind r}")
    | _, _ => none
  changed.toList ++ gives.toList ++ holds.toList

/-- How often an instruction did something, and a function that has it. -/
abbrev Found := Std.HashMap String (Nat × String)

def add (key at_ : String) (m : Found) : Found := m.insert key (match m[key]? with | some (n, x) => (n + 1, x) | none => (1, at_))

def nameOf (a : Action Op) : String := match a with
  | .op o _ _ _ => (((repr o).pretty.splitOn " ").head!.splitOn "\n").head!.replace "ReactCompiler.Code.Op." ""
  | _ => "a move"

def roleName (r : Role) : String := (repr r).pretty.replace "ReactCompiler.Rules.Role." ""

structure Counts where
  instructions : Nat := 0
  found : Found := {}

/-- Runs a program to its end, and watches its instructions. -/
partial def watch {P : Machine.Program} (P' : ReactCompiler.Program (Graph.form (running M P H))) (role : Fn → Action Op → Role) (name : Fn → String) (c : Conf (Graph.form (running M P H)))
    (now : List Running) (contexts : List Ref) (counts : Counts) (n : Nat := 0) : Except String Counts :=
  if n > budget then .error "no end" else
  let (now, contexts) : List Running × List Ref := match c.now with
    | .instr g =>
      if g.context == contexts then (now, contexts)
      else (if isCode g.store g.context then now.map fun i => { i with calls := i.calls || i.world.context.length < g.context.length } else now, g.context)
    | .function .. => (now, contexts)
  let (now, counts) : List Running × Counts := match c.now with
    | .function f p w => match (Graph.form (running M P H)).turn (P' f) p, p with
      | .runs _ args, .block _ (i :: _) _ _ => ({ action := i.action, role := role f i.action, args, world := w } :: now, { counts with instructions := counts.instructions + 1 })
      | _, _ => (now, counts)
    | .instr g => match (running M P H).step g, c.below, now with
      | .ends e w, .function f _ :: _, i :: now =>
        let found := (faults i e w).foldl (fun m why => add s!"{nameOf i.action}, which {roleName i.role}, {why}{if i.calls then ", with code of the program" else ""}" (name f) m) counts.found
        (now, { counts with found })
      | _, _, _ => (now, counts)
  match ReactCompiler.step P' c with
  | .next c => watch P' role name c now contexts counts (n + 1)
  | .ended _ _ => .ok counts
  | .needs g _ => .error s!"waits at {place g}"
  | .stopped => .error (match c.now with
    | .instr g => s!"stops at {place g}"
    | .function f _ _ => s!"stops in {name f}")

/-- What the instructions of a function are, by the passes that the compiler runs. Nothing is said of one for which they stop. -/
def rolesOf (l : Lowered) : Action Op → Role :=
  let fs := (l.functions.filter (·.1 == l.main) ++ l.functions.filter (·.1 != l.main)).map fun (n, f) => (n, f.markPredecessors)
  match passes {} (l.names.lookup ·) fs with
  | .ok p => p.role
  | .error _ => fun _ => .calls

/-- Runs a script with its functions as graphs. -/
def ofScript (r : Ready) (source : Facts.Source) (fs : List (String × Lowered)) (counts : Counts) : Except String Counts := do
  let c ← r.start source
  let .inl c ← goes r.P (isIn n%"GlobalDeclarationInstantiation") c | .error "the script has no declarations"
  let .inl c ← goes r.P (!isIn n%"GlobalDeclarationInstantiation" ·) c | .error "the script ends"
  let mut c := c
  for (name, l) in fs do
    let some f := globalFunction? c r.context name | .error s!"no function {name}"
    let some g := l.functions.lookup l.main | .error "no graph"
    c := asGraph c f l.main g
  let all : Std.HashMap Fn (Graph.Function Op Ask) := .ofList (fs.flatMap (·.2.functions))
  let roles : Std.HashMap Fn (Action Op → Role) := .ofList (fs.flatMap fun (_, l) => let role := rolesOf l; l.functions.map fun (f, _) => (f, role))
  let names : Std.HashMap Fn String := .ofList (fs.flatMap fun (x, l) => l.functions.map fun (f, _) => (f, x))
  watch (P := r.P) (fun f => all.getD f noFunction) (fun f => roles.getD f fun _ => .calls) (names.getD · "?") ⟨.instr c, []⟩ [] c.context counts

def report (counts : Counts) : IO UInt32 := do
  let all := counts.found.toList.mergeSort fun a b => b.2.1 ≤ a.2.1
  let own := all.filter fun (key, _) => !key.endsWith "with code of the program"
  IO.println s!"{counts.instructions} instructions. What their roles say isn't so for these, by their own steps:"
  for (key, n, x) in own do IO.println s!"  {n}  {key}: {x}"
  IO.println "and for these, when code of the program runs that nobody calls:"
  for (key, n, x) in all do if key.endsWith "with code of the program" then IO.println s!"  {n}  {key.dropEnd ", with code of the program".length}: {x}"
  return if own.isEmpty then 0 else 1

def both (a b : Counts) : Counts :=
  { instructions := a.instructions + b.instructions, found := b.found.fold (fun m key (n, x) => m.insert key (match m[key]? with | some (k, y) => (k + n, y) | none => (n, x))) a.found }

def main (files : List String) : IO UInt32 := do
  let r ← IO.ofExcept ready
  let tasks ← files.mapM fun (file : String) => do
    let source := Facts.Source.ofString (← IO.FS.readFile file)
    let script ← IO.ofExcept (read source)
    return (file, Task.spawn fun _ => ofScript r source ((graphs script).filterMap fun (x, l) => l.toOption.map (x, ·)) {})
  let mut counts : Counts := {}
  for (file, t) in tasks do match t.get with
    | .ok c => counts := both counts c
    | .error e => IO.println s!"{file}: {e}"
  report counts

/-- The same with functions that are made by chance. -/
def random (first count : Nat) : IO UInt32 := do
  let r ← IO.ofExcept ready
  let one (seed : Nat) : Except String Counts := do
    let source := Facts.Syntax.print (← Random.script [seed])
    ofScript r source ((graphs (← read source)).filterMap fun (x, l) => if x == s!"f{seed}" then l.toOption.map (x, ·) else none) {}
  let mut counts : Counts := {}
  for t in (List.range count).map fun i => Task.spawn fun _ => one (first + i) do
    if let .ok c := t.get then counts := both counts c
  report counts

end Tests.Roles
