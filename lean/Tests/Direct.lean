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
  (((converted source).getD "").splitOn ";").filter fun s =>
    ["_forms(", "_svg(", "_head(", "_scripts(", "_hover(", "_keys(", "_keepsFocus(", "_looks(", "_alone(", "_writers.", "_mounts.", "_events.", "_reactNames."].any fun p => s.startsWith p

/-- What a module becomes, without what is imported. -/
def rest (source : String) : String := (((converted source).getD "").splitOn "\"react-compiler/direct\";").getLastD ""

/-- What a module imports from `direct/index.js`. -/
def bringsNames (source : String) : List String :=
  ((((converted source).getD "").splitOn "}from\"react-compiler/direct\"").headD "" |>.splitOn "import{").getLastD "" |>.splitOn "," |>.map fun x => (x.splitOn " as ").headD ""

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
#guard needs "function A() { return jsx(\"body\", { children: 1 }); }" = [("A", "<body>")]
#guard needs "function A() { return jsx(\"link\", { rel: \"stylesheet\", href: \"a.css\", precedence: \"low\" }); }" = [("A", "the attribute precedence of <link>")]
#guard needs "function A({ f }) { return jsx(\"form\", { action: f }); }" = [("A", "the attribute action of <form>, when its value isn't written out")]
#guard needs "function A({ f }) { return jsx(\"input\", { onSelect: f }); }" = [("A", "the listener onSelect of <input>")]
#guard needs "import { useOptimistic } from \"react\"; function A() { return jsx(\"p\", { children: useOptimistic(1)[0] }); }" = [("A", "useOptimistic")]
#guard needs "import { B } from \"./b\"; const a = jsx(B, {});" = [("the module", "<B> of ./b")]
#guard needs "import * as R from \"react\"; function A() { return R.useOptimistic(0)[0]; }" = [("A", "useOptimistic")]
#guard needs "import * as R from \"react\"; export { R };" = [("the module", "what it exports of react")]
-- nobody knows what `safe` is, so the page keeps React
#guard needs "import * as R from \"react\"; const safe = { ...R }; function f() { return safe.useTransition(); }" = [("f", "useTransition")]
#guard needs "import { memo } from \"react\"; const A = memo(function A({ x }) { return jsx(\"p\", { children: x }); }); const a = jsx(A, { x: 1 });" = []

-- what is read of React as an object is that function alone, and not all of React
#guard (brings "import * as R from \"react\"; export const f = (x) => R.createElement(x);", bringsNames "import * as R from \"react\"; export const f = (x) => R.createElement(x);") =
  (["_looks()"], ["element", "looks", "c", "createElement"])
-- libraries that are no ES modules ask for it in another way
#guard rest "var r = __require(\"react\"), d = f(__require(\"react-dom\")), a = (0, __require(\"react\").createElement)(b), o = __require(\"other\");" =
  "_looks();var r=React,d=f(ReactDOM),a=createElement(b),o=__require(\"other\")"
-- but when it's a value the module gets all of it
#guard rest "import R from \"react\"; export const all = { ...R };" = "_looks();export const all={...React}"
#guard bringsNames "import R from \"react\"; export const all = { ...R };" = ["element", "looks", "React"]
#guard (rest "export const f = [jsx, jsxs];", bringsNames "export const f = [jsx, jsxs];") = ("export const f=[jsx,jsxs]", ["element", "jsx", "jsx"])
-- a module in which somebody looks at elements gets them as React has them, with the names that attributes have there
#guard brings "export const f = (x) => x.props.title, a = jsx(\"p\", { className: x });" = ["_looks()", "_reactNames.class=\"className\""]
#guard brings "function Tab() {} export const f = (x) => x.type === Tab, g = (x) => x.type === \"add\";" = ["_looks()"]
#guard brings "export const g = (x) => x.type === \"add\", a = jsx(\"p\", { className: x });" = []

/-! In a bundle the imports have short names, and so have the variables of functions. An import is renamed where no variable hides it. -/

/-- A module with its imports of React under names that nothing else has. -/
def renamed (source : String) : String := match Code.readText (Facts.Source.ofString source) with
  | .ok (_, script) => Facts.Source.toText (Facts.Syntax.print (withOwnNames script))
  | .error e => e

#guard renamed "import a, { useState as b } from \"react\"; function f(a) { return a + b(1); } const g = (x) => a.memo(x), h = { a, b() { return b; } };" =
  "import React,{useState,memo}from\"react\";function f(a){return a+useState(1)}const g=x=>memo(x),h={a:React,b(){return useState}}"
-- the same thing twice is there once, and what nobody uses isn't
#guard renamed "import { useRef as a, useId } from \"react\"; import * as r from \"react\"; f(a, r.useRef, (0, r.useRef)(1));" = "import{useRef}from\"react\";f(useRef,useRef,useRef(1))"
-- each way to declare a variable hides the import, where it holds
#guard renamed "import a from \"react\"; { let a = 1; f(a); } for (const a of x) f(a); try { f(a); } catch (a) { f(a); } switch (a) { case 1: let a; f(a); } (function a() { f(a); }); class B { a = a; }" =
  "import React from\"react\";{let a=1;f(a)}for(const a of x)f(a);try{f(React)}catch(a){f(a)}switch(React){case 1:let a;f(a)}(function a(){f(a)});class B{a=React}"
#guard renamed "import { useRef as a } from \"react\"; var b = { m(a) { return a; } }, c = ({ x: [a] }, ...d) => a, e = (...a) => a; function g() { f(a); { var a; } }" =
  "var b={m(a){return a}},c=({x:[a]},...d)=>a,e=(...a)=>a;function g(){f(a);{var a}}"
-- a name that something else has gets a number
#guard renamed "import { useRef as a } from \"react\"; function f(useRef) { return a(useRef); }" = "import{useRef as useRef_0}from\"react\";function f(useRef){return useRef_0(useRef)}"

end Tests.Direct
