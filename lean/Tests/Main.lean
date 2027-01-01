import Tests.Fixtures
import Tests.Components
import Tests.Random
import Tests.Passes
import Tests.Blocks
import Tests.Roles
import Tests.Needs
import Tests.Original.Main
import Tests.Converted
import Tests.Functions
import Tests.Runs

/-!
# The checks that are programs

- `lake exe react-compiler-check runs <file.js>…` runs each script four times: as it is, with its functions as graphs, with these as source again, and with its functions compiled. It says where
  these differ.
- `lake exe react-compiler-check print <file.js>` prints a script with the functions that come out.
- `lake exe react-compiler-check random <first> <count>` does the same as `runs` with functions that are made by chance. Each has a number, and the same number gives the same function.
- `lake exe react-compiler-check components <first> <count>` renders components that are made by chance, as they are and with the blocks that they remember. `component <number>` prints one of them.
- `lake exe react-compiler-check functions <file.js>` compares the function objects that the function `all` of a script makes as text and as a graph (`Tests/Functions.lean`).
- `lake exe react-compiler-check fixtures <directory>` counts how many functions of React Compiler's own test inputs are compiled, and why the others are left alone.
- `lake exe react-compiler-check flow <directory>` runs the passes of control flow on all of these, and counts what the check refuses.
- `lake exe react-compiler-check blocks <directory>` runs all passes on them, and counts the blocks that a function can remember, and why it can't remember others. With the beginning of a
  file's name it takes only those, and prints their trees.
- `lake exe react-compiler-check roles <file.js>…` runs scripts with their functions as graphs, and says where an instruction does something else than its role for the rules of React says. With
  `random <first> <count>` it does that with functions that are made by chance.
- `lake exe react-compiler-check needs <directory>` counts what the blocks that are remembered need of the rest of the program (spec 001 DEC-6).
- `lake exe react-compiler-check direct <directory>` counts how many components need no React, and what the others need it for (spec 003 FR2).
- `lake exe react-compiler-check original <directory>` compares each pass with React Compiler itself, for the functions that `tests/original/graphs.js` has written into the directory. With the
  beginning of a file's name it takes only those, and says more of what is different.
-/

open Tests

def main (args : List String) : IO UInt32 := do
  match args with
  | "runs" :: files =>
    let r ← IO.ofExcept ready
    let mut bad := 0
    for file in files do
      let script ← IO.ofExcept (read (Facts.Source.ofString (← IO.FS.readFile file)))
      let (graphs, fs) ← functions file script
      -- A program can see the text of its functions. So all four begin with the same text, which is printed, too.
      let source := Facts.Syntax.print script
      let all := [("as it is", r.asIs source), ("as graphs", r.withGraphs source graphs), ("printed again", r.asIs (Facts.Syntax.print (withFunctions script fs))),
        ("compiled", r.asIs (Facts.Syntax.print (withFunctions script (compiled script))))]
      match all.map (·.2.toOption) with
      | some a :: others =>
        if others.all fun b => b == some a then
          let blocks := remembered script
          let blocks := if blocks.isEmpty then "" else s!", remembering {(blocks.map (·.2)).sum} blocks of {blocks.length} functions"
          IO.println s!"{file}: the same, {a.printed.length} lines, {a.ended}{blocks}"
          continue
      | _ => pure ()
      bad := bad + 1
      IO.println s!"{file}: different"
      let first := (all.head?.bind (·.2.toOption)).getD { printed := [], ended := "" }
      for (what, x) in all do match x with
        | .error e => IO.println s!"  {what}: {e}"
        | .ok a => match (first.printed.zip a.printed).zipIdx.find? fun ((x, y), _) => x != y with
          | some ((x, y), i) => IO.println s!"  line {i + 1}: {x}\n  {what}: {y}"
          | none => if a != first then IO.println s!"  {what}: {a.printed.length} lines in place of {first.printed.length}, {a.ended}"
    return if bad == 0 then 0 else 1
  | ["print", file] =>
    let script ← IO.ofExcept (read (Facts.Source.ofString (← IO.FS.readFile file)))
    let (_, fs) ← functions file script
    for (x, f) in fs do IO.println s!"{x}: {Facts.Source.toText (Facts.Syntax.print [.func f])}"
    return 0
  | ["random", first, count] => Random.main (first.toNat?.getD 0) (count.toNat?.getD 0)
  | ["components", first, count] => Components.main (first.toNat?.getD 0) (count.toNat?.getD 0)
  | ["component", seed] =>
    IO.println s!"{Components.component (seed.toNat?.getD 0)}\n{"\n".intercalate (Components.props (seed.toNat?.getD 0))}"
    return 0
  | ["fixtures", dir] => Fixtures.main dir
  | ["direct", dir] => Converted.main dir
  | ["refused", dir] => Fixtures.refused dir
  | ["flow", dir] => Passes.main dir
  | "roles" :: "random" :: [first, count] => Roles.random (first.toNat?.getD 0) (count.toNat?.getD 0)
  | "roles" :: files => Roles.main files
  | ["functions", file] => Functions.main file
  | ["blocks", dir] => Blocks.main dir
  | ["needs", dir] => Needs.main dir
  | ["blocks", dir, name] => Blocks.main dir (some name)
  | ["original", dir] => Original.main dir none 12
  | ["original", dir, name] => Original.main dir (some name) 1000
  | _ =>
    IO.eprintln "usage: react-compiler-check runs <file.js>...\n       react-compiler-check print <file.js>\n       react-compiler-check random <first> <count>\n       react-compiler-check components <first> <count>\n       react-compiler-check component <number>\n       react-compiler-check fixtures <directory>\n       react-compiler-check flow <directory>\n       react-compiler-check blocks <directory> [<file>]\n       react-compiler-check roles <file.js>...\n       react-compiler-check roles random <first> <count>\n       react-compiler-check needs <directory>\n       react-compiler-check direct <directory>\n       react-compiler-check original <directory> [<file>]"
    return 2
where
  /-- The functions of a script as graphs, and what comes out for each. It says which ones are left alone. -/
  functions (file : String) (script : Facts.Syntax.Script) : IO (List (String × ReactCompiler.Code.Lowered) × List (String × Facts.Syntax.Func)) := do
    let mut gs := []
    let mut fs := []
    for (name, l) in graphs script do
      match l with
      | .error why => IO.println s!"{file}: {name} is no graph: {why}"
      | .ok l =>
        gs := gs ++ [(name, l)]
        match again name l with
        | .ok f => fs := fs ++ [(name, f)]
        | .error why => IO.println s!"{file}: {name} can't be printed: {why}"
    return (gs, fs)
