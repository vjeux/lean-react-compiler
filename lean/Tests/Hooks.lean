import ReactCompiler.Code.Compile

/-!
# Hooks under other names

A call of a hook has to happen in every render, so it must not be in a block. Whether something is a hook is seen by its name, and a module can give it another one. In each of these a component
remembers nothing, and says why.
-/

namespace Tests.Hooks

open ReactCompiler ReactCompiler.Code

/-- What comes of the component `A`, which calls `call`, in a module that begins with `before`. -/
def verdict (before call : String) : Option Verdict :=
  let source := "import * as React from \"react\"; import { useState, useState as state } from \"react\"; import { jsx } from \"react/jsx-runtime\"; " ++ before ++
    " export function A({ x }) { const n = " ++ call ++ "(x); return jsx(\"p\", { children: n }); }"
  match compileText .infer source with
  | .ok (_, said) => said.lookup "A"
  | .error _ => none

/-- It does the same as before, and there is a reason. -/
def remembersNothing : Option Verdict → Bool
  | some (.exact (some _)) => true
  | _ => false

-- a component is remembered when it calls something else
#guard verdict "const sync = React.version;" "sync" matches some (.remembers _)
-- and a hook by its name is called outside of the blocks
#guard verdict "" "useState" matches some (.remembers 1)

#guard remembersNothing (verdict "" "state")
#guard remembersNothing (verdict "const sync = useState;" "sync")
#guard remembersNothing (verdict "const sync = React.useSyncExternalStore;" "sync")
#guard remembersNothing (verdict "const sync = React[\" useId \".trim()] || (() => 1), sync_ = typeof window === \"undefined\" ? () => 1 : useState;" "sync_")
#guard remembersNothing (verdict "let sync; if (typeof window !== \"undefined\") sync = useState;" "sync")
#guard remembersNothing (verdict "const { useState: sync } = React;" "sync")
#guard remembersNothing (verdict "let sync; ({ useState: sync } = React);" "sync")
#guard remembersNothing (verdict "const sync = (x) => useState(x);" "sync")
#guard remembersNothing (verdict "const inner = useState, sync = (x) => inner(x);" "sync")

end Tests.Hooks
