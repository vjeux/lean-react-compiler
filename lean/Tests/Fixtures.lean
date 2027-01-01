import ReactCompiler.Code.Entry
import Tests.Runs

/-!
# The inputs of React Compiler's own tests

spec 001 FR10. Each file is a module in which JSX is already calls of `react/jsx-runtime`, and types are gone. React Compiler refuses those whose names begin with `error.`.
-/

namespace Tests.Fixtures

open Facts.Syntax
open ReactCompiler ReactCompiler.Code

/-- All files below a directory whose names end so, in order. -/
partial def files (dir : System.FilePath) (ending : String := ".js") : IO (Array System.FilePath) := do
  let mut all := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then all := all ++ (← files e.path ending) else if e.fileName.endsWith ending then all := all.push e.path
  return all

/-- The functions that are compiled when the file says so in its first line, as React Compiler's tests do. -/
def mode (source : String) : Mode := if ((source.splitOn "\n").head?.any fun l => (l.splitOn "@compilationMode:\"infer\"").length > 1) then .infer else .all

def read (source : String) : Except String Script := do
  let src := Facts.Source.ofString source
  let tree ← (parseModule src).mapError reprStr
  viewOf src tree

/-- What can't be right in the graphs of a function and of those within it, whatever the source is: a number that two arguments have, and a captured variable that a function writes as if it
were its own, so that nobody else sees it. -/
def faults (l : Lowered) : List String := l.functions.flatMap fun (n, f) =>
  let arguments := (f.context ++ f.params.map (·.place)).map (·.decl)
  let writes := f.blocks.flatMap fun b => b.instrs.flatMap fun i => match i.action with
    | .load _ => []
    | .store _ x _ | .declare _ x => [x.decl]
    | .op _ _ _ xs => xs.map (·.decl)
  (if arguments.eraseDups.length == arguments.length then [] else [s!"function {n} has the same variable twice as an argument"]) ++
    (f.context.filter fun x => writes.contains x.decl).map fun x => s!"function {n} writes ${x.decl}, which it captures, as its own"

/-- What came of a function. -/
structure Outcome where
  name : String
  /-- Why it is left alone. -/
  why : Option String
  /-- The functions within it, and itself. -/
  functions : Nat := 0
  faults : List String := []
  /-- Why no text comes out of its graphs. -/
  unprinted : Option String := none
  /-- Why it is left alone by the whole compiler. -/
  refused : Option String := none
  /-- How many blocks it remembers, and why it remembers none. -/
  blocks : Nat := 0
  forgets : Option String := none

def reason {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

def outcomes (source : String) : Except String (List Outcome) := do
  let m ← read source
  let tops := Entry.Outside.of m
  let outside := tops.find
  let compile (t : Top) : StateM (List Outcome) Func := do
    if Entry.isWanted (mode source) outside t then
      let name := t.name.getD ""
      modify ((match lower t.func t.isExpr outside with
        | .error e => { name, why := some e }
        | .ok l =>
          let f := (compileFunction outside true t (.ok { cache := "_c", changed := "_changed" })).mapError ReactCompiler.Refusal.reasons
          let (blocks, forgets) := match f.toOption.map (·.verdict) with
            | some (.remembers n) => (n, none)
            | some (.exact why) => (0, why)
            | _ => (0, none)
          { name, why := none, functions := l.functions.length, faults := faults l, unprinted := reason (again name l), refused := reason f, blocks, forgets }) :: ·)
    return t.func
  return ((eachTop compile m).run []).2.reverse

/-- `react-compiler-check refused <directory>` names the functions that the whole compiler leaves alone although they have a graph. -/
def refused (dir : String) : IO UInt32 := do
  for f in ← files dir do
    let source ← IO.FS.readFile f
    if let .ok (_, said) := compileText (mode source) source then
      if said.any fun (_, v) => v matches .alone "the module that comes out can't be read again" then IO.println s!"{f.fileName.getD ""} can't be read again"
    let .ok os := outcomes source | continue
    for o in os do if let some why := o.refused <|> o.forgets then IO.println s!"{f.fileName.getD ""} {o.name}: {why}"
  return 0

/-- How often each thing occurs, the most frequent first. -/
def counted (xs : List String) : List (String × Nat) :=
  let m : Std.HashMap String Nat := (xs.map fun x => (x.splitOn ": ").headD "").foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}
  m.toList.mergeSort fun a b => b.2 < a.2 || (a.2 == b.2 && a.1 ≤ b.1)

def main (dir : String) : IO UInt32 := do
  let all ← files dir
  let mut bad := 0
  for (what, isHere) in [("that React Compiler compiles", fun (f : System.FilePath) => !(f.fileName.getD "").startsWith "error."), ("that it refuses", fun f => (f.fileName.getD "").startsWith "error.")] do
    let here := all.filter isHere
    let mut unread := #[]
    let mut compiled := 0
    let mut inner := 0
    let mut alone := []
    let mut unprinted := []
    let mut refused := []
    let mut wrong := #[]
    let mut blocks := (0, 0)
    let mut forgets := []
    for f in here do
      match outcomes (← IO.FS.readFile f) with
      | .error e => unread := unread.push s!"{f}: {e}"
      | .ok os => for o in os do
        for w in o.faults do wrong := wrong.push s!"{f}: {o.name}: {w}"
        if let some why := o.unprinted then unprinted := why :: unprinted
        if let some why := o.refused then refused := why :: refused
        if o.blocks != 0 then blocks := (blocks.1 + 1, blocks.2 + o.blocks)
        if let some why := o.forgets then forgets := why :: forgets
        match o.why with
        | none => compiled := compiled + 1; inner := inner + o.functions
        | some why => alone := why :: alone
    IO.println s!"{here.size} files {what}, {unread.size} of them can't be read: {compiled} functions as graphs ({inner} with those within them), {alone.length} left alone, {wrong.size} faults"
    for (why, n) in counted alone do IO.println s!"  {n}  {why}"
    IO.println s!"  {compiled - unprinted.length} of these come back as text"
    for (why, n) in counted unprinted do IO.println s!"  {n}  {why}"
    IO.println s!"  {compiled - refused.length} go through the compiler"
    for (why, n) in counted refused do IO.println s!"  {n}  {why}"
    IO.println s!"  {blocks.1} of these remember something, {blocks.2} blocks in all"
    for (why, n) in counted forgets do IO.println s!"  {n}  {why}"
    for b in unread ++ wrong do IO.println s!"  {b}"
    bad := bad + wrong.size
  return if bad == 0 then 0 else 1

end Tests.Fixtures
