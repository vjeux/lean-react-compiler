import Tests.Fixtures
import ReactCompiler.Direct

/-!
# How many components need no React

`lake exe react-compiler-check direct <directory>` looks at each component in the modules of a directory, and says how many of them could be on a page without React today, and what the others need
it for (spec 003 FR2). A component counts as one of its module when it's a function at the top and makes JSX. What another module does with it isn't asked.
-/

namespace Tests.Converted

open Facts.Syntax
open ReactCompiler ReactCompiler.Code ReactCompiler.Direct

/-- Whether something makes JSX. -/
partial def jsxVisit (outside : String → Global) : Visit (StateM Bool) where
  expr e := do
    if (jsx? outside e).isSome then set true
    (jsxVisit outside).inExpr e
  stmt s := (jsxVisit outside).inStmt s
  stmts ss := ss.mapM (jsxVisit outside).stmt
  target e := (jsxVisit outside).inTarget e

/-- The components of a module, each with what it needs React for. -/
def componentsIn (module_ : Script) : List (String × List String) :=
  let module_ := withOwnNames module_
  let tops := Entry.Outside.of module_
  let outside := tops.find
  let why := whyNot module_
  module_.flatMap fun s => match (topsOf [s]).head?.bind (·.name) with
    | some x => if (((jsxVisit outside).stmt s).run false).2 then [(x, (why.filter (·.1 == x)).map (·.2))] else []
    | none => []

/-- What a component needs of a module that isn't there: with that one at hand, it may need no React for this. -/
def isOfOther (why : String) : Bool := why.startsWith "a hook from " || why.startsWith "a context from " || why.startsWith "<" && (why.splitOn "> of ").length == 2

/-- The same construct with another name in it is one reason: `the listener onSelect of <input>` and `the listener onSelect of <p>`. -/
def kindOf (why : String) : String :=
  if isOfOther why then "something of another module"
  else match why.splitOn " of <" with
    | [a, _] => a
    | _ => why

def main (dir : String) : IO UInt32 := do
  let files ← Fixtures.files dir
  let results ← files.mapM fun p => IO.asTask do return (Fixtures.read (← IO.FS.readFile p)).toOption.elim [] componentsIn
  let mut all : List (String × List String) := []
  for t in results do all := all ++ (← IO.ofExcept t.get)
  let free := all.filter (·.2.isEmpty)
  let others := all.filter fun (_, why) => !why.isEmpty && why.all isOfOther
  IO.println s!"{all.length} components: {free.length} need no React, and {others.length} need it only for components, hooks and contexts of other modules"
  let kinds := (all.flatMap fun (_, why) => (why.map kindOf).eraseDups)
  let counts := (kinds.eraseDups.map fun k => (k, kinds.count k)).toArray.qsort fun a b => a.2 > b.2
  for (k, n) in counts.toList.take 40 do IO.println s!"  {n}  {k}"
  return 0

end Tests.Converted
