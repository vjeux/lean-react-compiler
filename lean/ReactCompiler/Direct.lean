import ReactCompiler.Direct.Page

/-!
# Without React

A module whose components need no React (spec 003), or a page with React in it. The JavaScript of a component stays, with the blocks that it remembers.

- `Direct/React.lean` finds what stands for something of React, and gives it a name of its own.
- `Direct/Templates.lean` makes a template and its values of each piece of JSX, and says what can't be done yet.
- `Direct/Link.lean` puts the parts of `direct/index.js` into a page, and `Direct/Page.lean` does all of this for one. A module gets them by an import.

Nobody has to trust any of this: whether the page shows the same is decided by the check of the whole page (spec 003 FR1).
-/

namespace ReactCompiler.Direct

open Code (compileModule readText Mode Verdict)

/-- What came of a text. -/
structure Result where
  /-- The module or page without React, or what it needs React for, each with the function that it is in. -/
  out : Except (List (String × String)) String
  /-- What came of each function of a module. -/
  said : List (String × Verdict) := []
  /-- The version of the React in a page. -/
  version : Option String := none

/-- A module or a page as text, and what it becomes: first its blocks, and then its templates. A page gets no new blocks. -/
def compileText (mode : Mode) (source : String) : Except String Result := do
  let (isModule, script) ← readText (Facts.Source.ofString source)
  let (out, said, version) ← if let some (out, version) := withoutReact (← runtimeScript) script then pure (out, [], version) else
    let script := withOwnNames script
    let o := compileModule mode isModule script
    let why := whyNot script
    let (own, names) := unique o.out
    pure (if why.isEmpty then .direct (giveBack names (convert names.taken own)) else .react why, o.said, none)
  match out with
  | .react why => return { out := .error why, said, version }
  | .direct out =>
    let text := Facts.Syntax.print out
    unless (readText text).toOption == some (isModule, out) do throw "what comes out can't be read again"
    return { out := .ok (Facts.Source.toText text), said, version }

end ReactCompiler.Direct
