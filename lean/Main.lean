import ReactCompiler.Code.Compile

/-!
# react-compiler

`lake exe react-compiler in.js -o out.js` compiles the components and hooks of a module, and says of each what came of it. JSX has to be calls of `react/jsx-runtime` already (spec 001 DEC-4).
-/

open ReactCompiler.Code

structure Options where
  input : Option String := none
  output : Option String := none
  mode : Mode := .infer

def usage : String := "usage: react-compiler <in.js> [-o <out.js>] [--all]

  -o <out.js>  where the module goes, instead of the standard output
  --all        all functions at the top of the module, as if each were a component or a hook"

def parse : List String → Options → Option Options
  | [], o => some o
  | "-o" :: path :: rest, o => parse rest { o with output := some path }
  | "--all" :: rest, o => parse rest { o with mode := .all }
  | x :: rest, o => if x.startsWith "-" || o.input.isSome then none else parse rest { o with input := some x }

def main (args : List String) : IO UInt32 := do
  let some { input := some input, output, mode } := parse args {} | IO.eprintln usage; return 2
  let source ← IO.FS.readFile input
  match compileText mode source with
  | .error why =>
    IO.eprintln s!"{input} can't be read: {why}"
    return 1
  | .ok (text, said) =>
    match output with
    | some path => IO.FS.writeFile path text
    | none => IO.println text
    for (name, v) in said do
      let what := match v with
        | .remembers 1 => "remembers 1 block"
        | .remembers n => s!"remembers {n} blocks"
        | .exact none => "the same"
        | .exact (some why) => s!"the same, and remembers nothing: {why}"
        | .alone why => s!"left alone: {why}"
        | .wrong said => s!"left alone, since it has a mistake.\n\n{said.printed source input}\n"
      IO.eprintln s!"{name}: {what}"
    return 0
