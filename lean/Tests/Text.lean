import ReactCompiler.Code.Compile

/-!
# Wrong texts

Nobody has to trust `codegen`, since its text is read again. So the texts here could come from a wrong one, and each of them has to be refused.
-/

namespace Tests.Text

open Facts.Syntax
open ReactCompiler ReactCompiler.Code

def parse (s : String) : Except String Func := do
  let src := Facts.Source.ofString s
  match ← viewOf src (← (parseScript src).mapError reprStr) with
  | [.func f] => return f
  | _ => throw "one function"

/-- `jsx` comes from React, and nothing else is known. -/
def outside (x : String) : Global := if x == "jsx" then .importSpecifier x "react/jsx-runtime" x else .global x

def tools : Memo.Tools := { cache := "_c", changed := "_changed" }

/-- What the compiler says to a text for a function. -/
def said (source text : String) : Except String Nat := do
  let f ← parse source
  let g ← ReactCompiler.Code.read outside true 0 { func := f, isExpr := false, name := f.name }
  let (_, c) ← g.accept (← (g.pass (some tools)).mapError Refusal.reasons) (← parse text) (some tools)
  return ((c.functions.lookup c.main).map fun d => (Blocks.stmtsBlocks d.tree.body).length).getD 0

def source : String := "function Box({ a, b }) { const box = [a, b]; return jsx('p', { children: box }); }"

/-- The text with another test, and with other lines after it. -/
def text (test : String) (gives : String := "$[1] = a; $[2] = b; $[3] = x; } const x = $[3]; return x; }") : String :=
  s!"function Box(t) \{ const $ = _c(4); const \{ a, b } = t; if ({test}) \{ const box = [a, b]; const x = jsx('p', \{ children: box }); {gives}"

def test : String := "$[1] === $[0] || _changed($[1], a) || _changed($[2], b)"

#guard said source (text test) matches .ok 1
#guard said source "function Box(t) { const { a, b } = t; const box = [a, b]; return jsx('p', { children: box }); }" matches .ok 0

/-! ## Something else than the function -/

#guard said source "function Box(t) { const { a, b } = t; const box = [b, a]; return jsx('p', { children: box }); }" matches .error _
#guard said source "function Box(t) { const { b, a } = t; const box = [a, b]; return jsx('p', { children: box }); }" matches .error _
#guard said source "function Box({ a, b } = {}) { const box = [a, b]; return jsx('p', { children: box }); }" matches .error _
#guard said source (text test "$[1] = a; $[2] = b; $[3] = box; } const x = $[3]; return x; }") matches .error _

/-! ## Something else than a block -/

-- A new cache isn't seen, and then a component whose properties are all *undefined* shows nothing.
#guard said source (text "_changed($[1], a) || _changed($[2], b)") matches .error _
-- `0` and `-0` are the same here.
#guard said source (text "$[1] === $[0] || $[1] !== a || $[2] !== b") matches .error _
#guard said source (text "$[1] === $[0] || _changed($[1], a)") matches .error _
#guard said source (text "$[1] === $[0] || _changed($[2], a) || _changed($[1], b)") matches .error _
#guard said source (text test "$[1] = b; $[2] = a; $[3] = x; } const x = $[3]; return x; }") matches .error _
#guard said source (text test "$[1] = a; $[2] = b; $[3] = x; } const x = $[2]; return x; }") matches .error _
-- The place that nobody may write, and places that aren't there.
#guard said source (text "$[0] === $[0] || _changed($[0], a) || _changed($[1], b)" "$[0] = a; $[1] = b; $[2] = x; } const x = $[2]; return x; }") matches .error _
#guard said source (text "$[3] === $[0] || _changed($[3], a) || _changed($[4], b)" "$[3] = a; $[4] = b; $[5] = x; } const x = $[5]; return x; }") matches .error _
-- Another function asks for a cache before this one does.
#guard said source s!"function Box(t) \{ const \{ a, b } = t; const $ = _c(4); if ({test}) \{ const box = [a, b]; const x = jsx('p', \{ children: box }); $[1] = a; $[2] = b; $[3] = x; } const x = $[3]; return x; }"
  matches .error _

/-! ## A block that the check of the blocks refuses -/

-- It looks at `b`, and doesn't say so.
#guard said source (text "$[1] === $[0] || _changed($[1], a)" "$[1] = a; $[2] = x; } const x = $[2]; return x; }") matches .error _
-- Somebody changes the array after the block.
#guard said "function Box({ a }) { const box = [a]; box.push(1); return jsx('p', { children: box }); }"
  "function Box(t) { const $ = _c(3); const { a } = t; if ($[1] === $[0] || _changed($[1], a)) { const box = [a]; $[1] = a; $[2] = box; } const box = $[2]; box.push(1); return jsx('p', { children: box }); }"
  matches .error _

end Tests.Text
