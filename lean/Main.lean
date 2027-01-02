import ReactCompiler.Code.Compile
import ReactCompiler.Direct

/-!
# react-compiler

`lake exe react-compiler in.js -o out.js` compiles the components and hooks of a module, and says of each what came of it. JSX has to be calls of `react/jsx-runtime` already (spec 001 DEC-4).
With `--direct` the module comes out without React (spec 003), or it says what it still needs React for. A whole page with React in it, as a bundler makes it, comes out without React, too.
-/

open ReactCompiler ReactCompiler.Code

structure Options where
  input : Option String := none
  output : Option String := none
  mode : Mode := .infer
  direct : Bool := false

def usage : String := "usage: react-compiler <in.js> [-o <out.js>] [--all] [--direct]

  -o <out.js>  where the module goes, instead of the standard output
  --all        all functions at the top of the module, as if each were a component or a hook
  --direct     without React. A module imports the code in direct/index.js from react-compiler/direct, and a page has it in it"

def parse : List String → Options → Option Options
  | [], o => some o
  | "-o" :: path :: rest, o => parse rest { o with output := some path }
  | "--all" :: rest, o => parse rest { o with mode := .all }
  | "--direct" :: rest, o => parse rest { o with direct := true }
  | x :: rest, o => if x.startsWith "-" || o.input.isSome then none else parse rest { o with input := some x }

def write (output : Option String) (text : String) : IO Unit := match output with
  | some path => IO.FS.writeFile path text
  | none => IO.println text

def tell (source input : String) (said : List (String × Verdict)) : IO Unit := said.forM fun (name, v) => do
  let what := match v with
    | .remembers 1 => "remembers 1 block"
    | .remembers n => s!"remembers {n} blocks"
    | .exact none => "the same"
    | .exact (some why) => s!"the same, and remembers nothing: {why}"
    | .alone why => s!"left alone: {why}"
    | .wrong said => s!"left alone, since it has a mistake.\n\n{said.printed source input}\n"
  IO.eprintln s!"{name}: {what}"

def run (args : List String) : IO UInt32 := do
  let some { input := some input, output, mode, direct } := parse args {} | IO.eprintln usage; return 2
  let source ← IO.FS.readFile input
  if direct then match Direct.compileText mode source with
    | .error why => IO.eprintln s!"{input} can't be read: {why}"; return 1
    | .ok { out := .error why, .. } =>
      IO.eprintln s!"{input} needs React:"
      for (name, what) in why do IO.eprintln s!"  {name}: {what}"
      return 1
    | .ok { out := .ok text, said, version } =>
      write output text
      tell source input said
      if let some v := version then if v != Direct.version then IO.eprintln s!"{input} has React {v} in it. What comes out does what React {Direct.version} does."
      return 0
  match compileText mode source with
  | .error why => IO.eprintln s!"{input} can't be read: {why}"; return 1
  | .ok (text, said) => write output text; tell source input said; return 0

/-- The program ends as soon as it has its answer. A check can have tasks left that nobody waits for, and Lean's runtime would wait for them when `main` returns, sometimes for ever. -/
def main (args : List String) : IO UInt32 := do
  let code ← run args
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
