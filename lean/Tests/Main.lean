import Tests.Passes
import Tests.Runs

/-!
# The checks that are programs

- `lake exe react-compiler-check runs <file.js>…` runs each script twice, as it is and with its functions as graphs, and says where the two differ.
- `lake exe react-compiler-check fixtures <directory>` counts how many functions of React Compiler's own test inputs are compiled, and why the others are left alone.
- `lake exe react-compiler-check flow <directory>` runs the passes of control flow on all of these, and counts what the check refuses.
-/

open Tests

def main (args : List String) : IO UInt32 := do
  match args with
  | "runs" :: files =>
    let r ← IO.ofExcept ready
    let mut bad := 0
    for file in files do
      let source ← IO.FS.readFile file
      let fs ← IO.ofExcept (graphs source)
      for (name, l) in fs do if let .error why := l then IO.println s!"{file}: {name} is no graph: {why}"
      let asIs := r.asIs source
      let withGraphs := r.withGraphs source (fs.filterMap fun (name, l) => l.toOption.map (name, ·))
      match asIs, withGraphs with
      | .ok a, .ok b => if a == b then IO.println s!"{file}: the same, {a.printed.length} lines, {a.ended}" else
          bad := bad + 1
          IO.println s!"{file}: different\n  as it is: {repr a}\n  as graphs: {repr b}"
      | a, b =>
        bad := bad + 1
        let show_ : Except String Result → String | .ok a => s!"{repr a}" | .error e => e
        IO.println s!"{file}:\n  as it is: {show_ a}\n  as graphs: {show_ b}"
    return if bad == 0 then 0 else 1
  | ["fixtures", dir] => Fixtures.main dir
  | ["flow", dir] => Passes.main dir
  | _ =>
    IO.eprintln "usage: react-compiler-check runs <file.js>...\n       react-compiler-check fixtures <directory>\n       react-compiler-check flow <directory>"
    return 2
