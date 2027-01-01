import ReactCompiler.Direct

/-!
# Modules without React

What `react-compiler --direct` makes of a module (spec 003), and what it says of one that needs React. Whether the page shows the same is tried in `tests/page`.
-/

namespace Tests.Direct

open ReactCompiler Direct

def imports : String := "import { jsx, jsxs, Fragment } from \"react/jsx-runtime\";"

/-- The templates of a module, as they come out. -/
def templates (source : String) : List String := match compileText .all (imports ++ source) with
  | .ok (.direct text, _) => (text.splitOn "const _t").tail.map fun t => (((t.splitOn "_=").getD 1 "").splitOn ";").headD ""
  | _ => []

/-- What a module needs React for. -/
def needs (source : String) : List (String × String) := match compileText .all (imports ++ source) with
  | .ok (.react why, _) => why
  | _ => []

-- what is written out is in the template, and the rest are its values
#guard templates "const a = jsxs(\"p\", { title: x, children: [\"Hi \", x, \", \", jsx(\"b\", { children: n })] });" = ["[\"p\",{title:0},[\"Hi \",1,\", \",[\"b\",{},[2]]]]"]
-- one with a key is another piece
#guard templates "const a = jsx(\"ul\", { children: jsx(\"li\", { children: x }, k) });" = ["[\"li\",{},[0]]", "[\"ul\",{},[0]]"]
-- for React an array with one child isn't the same as the child, and nobody knows how many there are with `...`
#guard templates "const a = jsx(\"p\", { className: \"c\", children: [x] }), b = jsxs(\"p\", { children: [\"a\", ...xs] });" = ["[\"p\",{class:\"c\"},[0]]", "[\"p\",{},[0]]"]
-- the same template is there once
#guard (templates "const a = jsx(\"p\", { children: x }), b = jsx(\"p\", { children: y });").length = 1

#guard needs "function A() { return jsx(\"input\", { value: 1 }); }" = [("A", "<input>"), ("A", "the attribute value of <input>")]
#guard needs "import { useId } from \"react\"; function A() { return jsx(\"p\", { children: useId() }); }" = [("A", "useId")]
#guard needs "import { B } from \"./b\"; const a = jsx(B, {});" = [("the module", "<B>, which is no function of this module")]
#guard needs "function A(p) { return jsx(\"p\", { ...p }); }" = [("A", "<p> with properties that aren't written out")]
#guard needs "import * as R from \"react\"; function A() { return R.useState(0)[0]; }" = [("A", "React.useState")]
#guard needs "import { memo } from \"react\"; const A = memo(function A({ x }) { return jsx(\"p\", { children: x }); }); const a = jsx(A, { x: 1 });" = []

end Tests.Direct
