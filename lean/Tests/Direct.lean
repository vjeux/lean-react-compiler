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

/-- What comes out of a module, when it needs no React. -/
def converted (source : String) : Option String := match compileText .all (imports ++ source) with
  | .ok (.direct text, _) => some text
  | _ => none

/-- What a module asks of `direct/index.js` before it does anything else. -/
def brings (source : String) : List String :=
  (((converted source).getD "").splitOn ";").filter fun s => ["_forms(", "_svg(", "_hover(", "_keepsFocus(", "_alone(", "_writers.", "_mounts.", "_events."].any fun p => s.startsWith p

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

-- React leaves out what can't be the name of an attribute, and writes some in a way of their own
#guard templates "const a = jsx(\"label\", { htmlFor: \"x\", \"a b\": 1, strokeWidth: 2 });" = ["[\"label\",{for:\"x\",[\"a b\"]:0,[\"stroke-width\"]:1},[]]"]
-- a module brings what its attributes need, and nothing else
#guard brings "const a = jsx(\"button\", { type: \"button\", disabled: d, onClick: f, \"aria-label\": l });" =
  ["_keepsFocus()", "_writers.disabled=_flag", "_events.click=\"onClick\""]
#guard brings "const a = jsx(\"input\", { type: \"text\", value: x, onChange: f });" = ["_forms()", "_keepsFocus()"]
#guard brings "const a = jsx(\"p\", { onLoad: f, onMouseEnterCapture: f, onFoo: f, onDoubleClick: f });" = ["_alone(\"load\",\"onLoad\")", "_hover()", "_events.dblclick=\"onDoubleClick\""]
-- properties that aren't written out, and a type that nobody knows, are for the page to look at. A component of this module has no such type, also when a block has it in a variable
#guard (converted "function A(p) { return jsx(\"p\", { ...p }); }").any fun t => (t.splitOn "_elementJsx(\"p\",").length == 2
#guard (converted "function A({ as: T }) { return jsx(T, {}); }").any fun t => (t.splitOn "_elementJsx(").length == 2
#guard (converted "function B() { return 1; } export function A({ x }) { return jsx(\"p\", { children: jsx(B, { x }) }); }").any fun t => (t.splitOn "Jsx").length == 1

#guard needs "function A(p) { return jsx(\"input\", { value: 1, ...p }); }" = []
#guard needs "function A() { return jsx(\"title\", { children: 1 }); }" = [("A", "<title>")]
#guard needs "function A({ f }) { return jsx(\"form\", { action: f }); }" = [("A", "the attribute action of <form>, when its value isn't written out")]
#guard needs "function A({ f }) { return jsx(\"input\", { onSelect: f }); }" = [("A", "the listener onSelect of <input>")]
#guard needs "import { useId } from \"react\"; function A() { return jsx(\"p\", { children: useId() }); }" = [("A", "useId")]
#guard needs "import { B } from \"./b\"; const a = jsx(B, {});" = [("the module", "<B> of ./b")]
#guard needs "import * as R from \"react\"; function A() { return R.useState(0)[0]; }" = [("A", "React.useState")]
#guard needs "import { memo } from \"react\"; const A = memo(function A({ x }) { return jsx(\"p\", { children: x }); }); const a = jsx(A, { x: 1 });" = []

end Tests.Direct
