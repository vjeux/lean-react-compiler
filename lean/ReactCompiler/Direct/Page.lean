import ReactCompiler.Direct.Templates
import DirectText

/-!
# A page without React

A page is one script with React in it. `withoutReact` takes React out, makes templates of the JSX, and puts the parts of `direct/index.js` there that the page needs. All of that is done among the
statements where React was. Nobody has to trust it: `react-compiler-page` asks the check of whole pages whether both show the same.
-/

namespace ReactCompiler.Direct

open Facts.Syntax

/-- Does something with the statements behind `place`. -/
partial def atPlace {m : Type → Type} [Monad m] (f : List Stmt → m (List Stmt)) : Visit m where
  expr e := (atPlace f).inExpr e
  stmt s := (atPlace f).inStmt s
  stmts ss := do
    let (ds, rest) := ss.span (· matches .directive _)
    match rest with
    | s :: rest => if s == place then return ds ++ (← f rest) else return ds ++ (← (s :: rest).mapM (atPlace f).stmt)
    | [] => return ss
  target e := (atPlace f).inTarget e

/-- `direct/index.js` -/
def runtimeScript : Except String Script := (Code.readText (Facts.Source.ofString runtimeText)).map (·.2)

/-- Whether a program is a script, which a page can have as it is. -/
def isScript (ss : Script) : Bool := !ss.any fun | .importFrom .. | .exportAll .. | .exportNames .. | .exportDecl _ | .exportDefault _ => true | _ => false

/-- What came of a module, or of a page. -/
inductive Outcome where
  | direct (out : Script)
  /-- It needs React, for these constructs, each with the function that it is in. -/
  | react (why : List (String × String))

/-- The version of React that `direct/index.js` follows. -/
def version : String := "19.3.1"

/-- The page without React, where `runtime` is `direct/index.js`, or nothing when it has no React in it. Its components remember what they did before. In a minified page no name says any more which
function is a component and which one a hook, so blocks have to be there already, or come with the check of the whole page. The other result is the version of its React. -/
def withoutReact (runtime page : Script) : Option (Outcome × Option String) :=
  let { imports, rest, isPlaced, missing, version } := imported true page
  if !isScript page || !isPlaced then none else some <| (·, version) <|
  if !missing.isEmpty then .react (missing.map fun x => ("the page", s!"{x}, a module of React, as a value")) else
  let (own, names) := unique rest
  let change (body : List Stmt) : StateM (List (String × String) × Std.HashSet String) (List Stmt) := do
    let module_ := imports ++ body
    modify fun (why, hides) => (why ++ whyNot module_, hides)
    let .importFrom { some_, .. } _ _ :: body := convert names.taken module_ | return body
    let { stmts, globals } := link runtime (names.taken.union (Code.namesIn body)) (some_.getD [])
    -- a variable beside them must not hide what the parts of `direct/index.js` expect to be there
    let hides := ((Code.Scopes.lexical body).map (·.1) ++ body.flatMap Code.Scopes.varNames).filter fun x => (names.original[x]?).any globals.contains
    modify fun (why, all) => (why, all.insertMany hides)
    return stmts ++ body
  let (out, why, hides) := ((atPlace change).stmts own).run ([], {})
  if why.isEmpty then .direct (giveBack names out hides) else .react (why.map fun (x, what) => ((names.original[x]?).getD x, what))

/-- The same with the text of a page, when it needs no React. -/
def pageWithoutReact (page : Facts.Source) : Except String Facts.Source := do
  let script ← viewOf page (← (parseScript page).mapError reprStr)
  match withoutReact (← runtimeScript) script with
  | some (.direct out, _) => return Facts.Syntax.print out
  | some (.react why, _) => throw (", ".intercalate (why.map fun (f, x) => s!"{f}: {x}"))
  | none => throw "nothing in it looks like the modules of React"

end ReactCompiler.Direct
