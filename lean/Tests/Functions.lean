import Tests.Runs

/-!
# The function objects of a text and of its graph

The text makes a function object with the algorithms of the standard, which read the syntax of the function. A graph has no syntax, so `React.Function` has steps of its own. Both have to make the
same object, but for the four fields that nobody may look at (`isOwn`). `lake exe react-compiler-check functions <file.js>` runs the function `all` of a script as text and as a graph, and compares
each object that it gives to `Object.is`.
-/

namespace Tests.Functions

open Ecma Ecma.Machine ReactCompiler ReactCompiler.Code
open Facts (Source)

/-- The fields that belong to a function of the program alone. -/
def own : List Name := [n%"ECMAScriptCode", n%"Environment", n%"SourceText", n%"FormalParameters"]

def text (s : M.Str) : String := Source.toText (M.strUnits s)

mutual
/-- A value as text, with what is in its cells, `depth` cells deep. `hidden` has the fields that are left out. -/
partial def value (hidden : List Name) (σ : M.Store) (depth : Nat) : Value M → String
  | .obj r | .record r => if depth == 0 then "a cell" else cell hidden σ depth r
  | .list r => s!"{(M.elems σ r).map (value hidden σ (depth - 1))}"
  | .str s => s!"'{text s}'"
  | .num x => match M.numView x with | .real q => s!"{q}" | _ => "another number"
  | .enum n => s!"~{Name.toString n}~"
  | .alg a | .closure a _ => Name.toString a
  | .bool b => s!"{b}"
  | .undefined => "undefined"
  | .null => "null"
  | .text s => s!"text {text s}"
  | .node .. => "a node"
  | _ => "something else"
partial def cell (hidden : List Name) (σ : M.Store) (depth : Nat) (r : Ref) : String :=
  let fields := (M.fields σ r).map fun (f, v) => s!"[[{Name.toString f}]] {if hidden.contains f then "hidden" else value hidden σ (depth - 1) v}"
  let props := (M.props σ r).map fun (k, p) =>
    let key := match k with | .str s => text s | .sym _ => "a symbol"
    match p with
    | .data v w e c => s!"{key}: {value hidden σ (depth - 1) v.val} {w} {e} {c}"
    | _ => s!"{key}: an accessor"
  s!"{((M.kind σ r).map Name.toString).getD "nothing"} {fields} {props}"
end

/-- What `Object.is` gets when it begins. -/
def given (c : Config M H) : Option (M.Store × Ref) := match c.frames with
  | .alg a 0 L _ :: _ => match Nat.beq a n%"%Object.is%", local? L 2 with
    | true, .obj r => some (c.store, r)
    | _, _ => none
  | _ => none

abbrev Given := Array (M.Store × Ref)

def Given.more (out : Given) (c : Config M H) : Given := match given c with | some x => out.push x | none => out

partial def ofText (P : Machine.Program) (c : Config M H) (out : Given := #[]) : Given := match Machine.step P H c with
  | .next d => ofText P d (out.more c)
  | _ => out

partial def ofGraph {P : Machine.Program} (P' : ReactCompiler.Program (Graph.form (running M P H))) (c : Conf (Graph.form (running M P H))) (out : Given := #[]) : Given :=
  match ReactCompiler.step P' c with
  | .next d => ofGraph P' d (match c.now with | .instr g => out.more g | _ => out)
  | _ => out

/-- How deep the cells are compared: the function, its `prototype`, and what that has. -/
def deep : Nat := 3

/-- The objects of both, and the first one that isn't the same, when `hidden` is left out. -/
def compare (a b : Given) (hidden : List Name) : Option (String × String) :=
  ((a.zip b).map fun ((σ, r), (τ, s)) => (cell hidden σ deep r, cell hidden τ deep s)).find? fun (x, y) => x != y

def main (path : String) : IO UInt32 := do
  let r ← IO.ofExcept ready
  let source := Source.ofString (← IO.FS.readFile path)
  let c ← IO.ofExcept (r.start source)
  let some (.ok l) := (graphs (← IO.ofExcept (read source))).lookup "all" | throw (.userError "no graph of `all`")
  let a := ofText r.P c
  let .inl d ← IO.ofExcept (goes r.P (isIn n%"GlobalDeclarationInstantiation") c) | throw (.userError "no declarations")
  let .inl d ← IO.ofExcept (goes r.P (!isIn n%"GlobalDeclarationInstantiation" ·) d) | throw (.userError "the script ends")
  let some o := globalFunction? d r.context "all" | throw (.userError "no function `all`")
  let all : Std.HashMap Fn (Graph.Function Op Ask) := .ofList l.functions
  let b := ofGraph (P := r.P) (fun f => all.getD f noFunction) ⟨.instr (asGraph d o l.main (all.getD l.main noFunction)), []⟩
  if a.isEmpty || a.size != b.size then IO.println s!"{path}: the text gives {a.size} objects, the graph {b.size}"; return 1
  if let some (x, y) := compare a b own then IO.println s!"{path}: different\n  text:  {x}\n  graph: {y}"; return 1
  -- Without this the comparison could be one that sees nothing.
  for f in own do
    if ((a.zip b).all fun (x, y) => (compare #[x] #[y] (own.erase f)).isNone) then IO.println s!"{path}: nobody sees [[{Name.toString f}]]"; return 1
  IO.println s!"{path}: {a.size} function objects are the same, but for what belongs to them alone"
  return 0

end Tests.Functions
