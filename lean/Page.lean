import ReactCompiler.Whole.Compile
import ReactCompiler.Direct.Page

/-!
# react-compiler-page

`lake exe react-compiler-page in.js -o out.js` compiles a page: one script with all that it needs, React included, as a bundler makes it. What comes out is the page itself or shows the same,
whatever the visitor does and however often: that is checked, and the check has a theorem (spec 001 FR11, `ReactCompiler.Whole.compile_same`). It takes a while: seconds with a small React, and
minutes to hours with the real one.

With `--direct` it tries a page without React first (spec 003 FR1). React stays when something in the page needs it, and when the check doesn't say that both show the same.
-/

open ReactCompiler

structure Options where
  input : Option String := none
  output : Option String := none
  page : Facts.Pages := Facts.Click.pages
  most : Nat := 8
  direct : Bool := false

def usage : String := "usage: react-compiler-page [--direct] [--dom] <in.js> [-o <out.js>] [--most <n>]
       react-compiler-page test <page.js>…

  --direct     without React, where the check says that the page shows the same
  --dom        the script gets a document, and not only a button
  -o <out.js>  where the page goes, instead of the standard output
  --most <n>   how many pages are checked at most, each with other blocks. Without it these are 8
  test         the first line of each page says how many blocks it has to remember: // 5 of 6"

def parse : List String → Options → Option Options
  | [], o => some o
  | "-o" :: path :: rest, o => parse rest { o with output := some path }
  | "--dom" :: rest, o => parse rest { o with page := Facts.Dom.pages }
  | "--direct" :: rest, o => parse rest { o with direct := true }
  | "--most" :: n :: rest, o => n.toNat?.bind fun most => parse rest { o with most }
  | x :: rest, o => if x.startsWith "-" || o.input.isSome then none else parse rest { o with input := some x }

/-- How many blocks are remembered, and how many there are. -/
def counted {W : Facts.Pages} {src : Facts.Source} (o : Whole.Outcome W src) : String :=
  let all := o.functions.filterMap fun (_, said) => said.toOption
  s!"{(all.map (·.1)).sum} of {(all.map (·.2)).sum}"

def test (files : List String) : IO UInt32 := do
  let mut bad := 0
  for file in files do
    let source ← IO.FS.readFile file
    let o := Whole.compileWith (m := Id) (fun _ => ()) Facts.Click.pages (Facts.Source.ofString source) 100
    let isRight := source.startsWith s!"// {counted o}\n"
    unless isRight do bad := bad + 1
    IO.println s!"{if isRight then "" else "WRONG: "}{file}: {counted o}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

def run (args : List String) : IO UInt32 := do
  if let "test" :: files := args then return ← test files
  let some { input := some input, output, page := W, most, direct } := parse args {} | IO.eprintln usage; return 2
  let source ← IO.FS.readFile input
  let started ← IO.monoMsNow
  let say (what : String) : IO Unit := do IO.eprintln s!"[{((← IO.monoMsNow) - started) / 1000} s] {what}"
  let o ← Whole.compileWith (m := IO) (W := W) (src := Facts.Source.ofString source) (most := most) (direct := if direct then some Direct.pageWithoutReact else none) fun
    | .asksDirect blocks bytes => say s!"does the page show the same without React, with {blocks.length} blocks ({bytes} bytes)?"
    | .needsReact why => say s!"it needs React: {why}"
    | .asks blocks bytes => say s!"does the page show the same with {blocks.length} blocks ({bytes} bytes)?"
    | .hears isSame => say (if isSame then "yes" else "no")
    | .isUnknown true => say "the check doesn't say that it does, so React stays"
    | .isUnknown false => say "the check can't follow this page, so it stays as it is"
  let text := Facts.Source.toText o.page.out
  match output with
  | some path => IO.FS.writeFile path text
  | none => IO.println text
  if direct then IO.eprintln (if o.isDirect then "React is gone" else "React stays")
  for (name, said) in o.functions do
    IO.eprintln s!"{name}: {match said with | .ok (kept, all) => s!"remembers {kept} of {all} blocks" | .error why => s!"as it was: {why}"}"
  if o.functions.isEmpty then IO.eprintln s!"{input} has no component and no hook"
  return 0

/-- The program ends as soon as it has its answer. A check can have tasks left that nobody waits for, and Lean's runtime would wait for them when `main` returns, sometimes for ever. -/
def main (args : List String) : IO UInt32 := do
  let code ← run args
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
