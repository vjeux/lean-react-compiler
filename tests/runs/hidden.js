"use strict";
// Components with objects that have code which runs although nobody calls it: a getter, `valueOf`, an iterator, a trap of a proxy. It changes the object that it belongs to, and the component has
// made that itself. So each render has to make a new one: when only the call that makes it is remembered, the next render gets one that isn't new any more, and shows another number.
let caches = [], next = 0, states = [], nextState = 0;
function _c(n) { if (next === caches.length) caches.push(Array(n).fill(caches)); return caches[next++]; }
function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
function useState(x) { const i = nextState++; if (!(i in states)) states[i] = typeof x === "function" ? x() : x; return [states[i], (y) => { states[i] = typeof y === "function" ? y(states[i]) : y; }]; }
function jsx(type, props, key) { return { type, props, key }; }
const jsxs = jsx;
const show = (x) => x === null || x === undefined || typeof x === "boolean" ? "" : Array.isArray(x) ? x.map(show).join("") : typeof x === "object" ?
  typeof x.type === "function" ? show(x.type(x.props)) : "<" + x.type + Object.keys(x.props).filter((k) => k !== "children").map((k) => " " + k + "=" + (typeof x.props[k] === "function" ? "f" : String(x.props[k]))).join("") + ">" + show(x.props.children) + "</>" :
  Object.is(x, -0) ? "-0" : String(x);
function render(C, list, events = () => {}) {
  caches = []; states = [];
  const out = [];
  for (const props of list) {
    next = 0; nextState = 0;
    try { const x = C(props); out.push(show(x)); events(x, props); } catch (e) { out.push("throws " + e.name); }
  }
  print(C.name + " " + out.join(" | "));
}
const twice = [{ name: "a" }, { name: "b" }, { name: "b" }];

function make() { return { n: 0, get a() { return ++this.n; }, valueOf() { return ++this.n; }, [Symbol.iterator]: function* () { while (this.n < 9) yield ++this.n; } }; }
function makeText() { const t = { n: 0, toString() { return "k" + ++t.n; } }; return t; }
function makeProxy() {
  let n = 0;
  return new Proxy({}, { get: (_, k) => k === "a" ? ++n : undefined, has: () => ++n > 1, ownKeys: () => ["k" + ++n], getOwnPropertyDescriptor: () => ({ value: n, enumerable: true, configurable: true }), deleteProperty: () => ++n > 1, set: () => (++n, true) });
}
function makeClass() { let n = 0; return class { static [Symbol.hasInstance]() { return ++n > 1; } }; }
function* makeNumbers() { yield 1; yield 2; yield 3; }
function makeBox() { return { b: make() }; }
function define(o) { let n = 0; Object.defineProperty(o, "a", { get: () => ++n }); }
function goesBy(a) { let n = 0; a[Symbol.iterator] = function* () { yield ++n; }; }
function tag() { return make(); }
function makeSetter() { return { set b(v) { v.n++; } }; }
function makeTest() { return class { static [Symbol.hasInstance](v) { v.n++; return true; } }; }

function Load({ name }) { const x = make(), a = x.a; return jsx("p", { children: [a, name] }); }
function LoadAt({ name }) { const x = makeProxy(), k = "a", a = x[k]; return jsx("p", { children: [a, name] }); }
function Pick({ name }) { const { a } = make(); return jsx("p", { children: [a, name] }); }
function First({ name }) { const [a] = makeNumbers(); return jsx("p", { children: [a, name] }); }
function Deep({ name }) { const { list: [a] } = { list: makeNumbers() }; return jsx("p", { children: [a, name] }); }
function Spread({ name }) { const x = makeNumbers(), a = [...x]; return jsx("p", { children: [a, name] }); }
function Argument({ name }) { const x = makeNumbers(), a = Math.max(0, ...x); return jsx("p", { children: [a, name] }); }
function Collect({ name }) { const x = makeNumbers(), a = new Set(x); return jsx("p", { children: [a.size, name] }); }
function From({ name }) { const x = makeNumbers(), a = Array.from(x); return jsx("p", { children: [a, name] }); }
function Copy({ name }) { const x = make(), { a } = { ...x }; return jsx("p", { children: [a, name] }); }
function Attributes({ name }) { const x = makeProxy(); return jsx("p", { ...x, children: name }); }
function Rest({ name }) { const { b, ...a } = makeProxy(); return jsx("p", { children: [Object.keys(a), name] }); }
function Add({ name }) { const x = make(), a = x + 1; return jsx("p", { children: [a, name] }); }
function Less({ name }) { const x = make(), a = x < 2; return jsx("p", { children: [String(a), name] }); }
function Equal({ name }) { const x = make(), a = x == 1; return jsx("p", { children: [String(a), name] }); }
function Minus({ name }) { const x = make(), a = -x; return jsx("p", { children: [a, name] }); }
function Template({ name }) { const x = makeText(), a = `${x}`; return jsx("p", { children: [a, name] }); }
function Text({ name }) { const x = makeText(), a = String(x); return jsx("p", { children: [a, name] }); }
function Joined({ name }) { const x = makeText(), a = [x].join("-"); return jsx("p", { children: [a, name] }); }
function Key({ name }) { const x = makeText(), a = { [x]: 1 }; return jsx("p", { children: [Object.keys(a), name] }); }
function KeyOf({ name }) { const x = makeText(), a = { k1: 1, k2: 2 }[x]; return jsx("p", { children: [a, name] }); }
function In({ name }) { const x = makeProxy(), a = "a" in x; return jsx("p", { children: [String(a), name] }); }
function Is({ name }) { const C = makeClass(), a = name instanceof C; return jsx("p", { children: [String(a), name] }); }
function Names({ name }) { const x = makeProxy(), a = Object.keys(x); return jsx("p", { children: [a, name] }); }
function Write({ name }) { const x = makeProxy(); x.b = 1; const a = x.a; return jsx("p", { children: [a, name] }); }
function Delete({ name }) { const x = makeProxy(), a = delete x.b; return jsx("p", { children: [String(a), name] }); }
function Under({ name }) { const x = { __proto__: make() }, a = x.a; return jsx("p", { children: [a, name] }); }
function Update({ name }) { let x = make(); x++; return jsx("p", { children: [x, name] }); }
function UpdateAt({ name }) { const x = make(); x.n++; const a = x.a; return jsx("p", { children: [a, name] }); }
function Loop({ name }) { const x = makeProxy(), all = []; for (const k in x) all.push(k); return jsx("p", { children: [all, name] }); }
function Inner({ name }) { const x = make(), read = () => x.a; return jsx("p", { children: [read(), name] }); }
function Either({ name }) { const x = name === "a" ? make() : make(), a = x + 1; return jsx("p", { children: [a, name] }); }
function Given({ name }) { const v = make(), x = makeSetter(); x.b = v; return jsx("p", { children: [v.a, name] }); }
function Tested({ name }) { const v = make(), C = makeTest(), a = v instanceof C; return jsx("p", { children: [String(a), v.a, name] }); }

function Shared({ name }) { let x = make(); const get = () => x; x++; return jsx("p", { children: [get(), name] }); }

function Slice({ name }) { const x = make(), a = [1, 2, 3].slice(x); return jsx("p", { children: [a, name] }); }
function Match({ name }) { const x = /a/g, a = x.test("aba"), b = x.test("aba"); return jsx("p", { children: [String(a), String(b), x.lastIndex, name] }); }
// Here the component has written the object down, or it's within another one, or a function of the language gets it.
function Defined({ name }) { const o = {}; define(o); const a = o.a; return jsx("p", { children: [a, name] }); }
function Iterated({ name }) { const l = [1]; goesBy(l); const [a] = l; return jsx("p", { children: [a, name] }); }
function Part({ name }) { const x = makeBox(), a = x.b + 1; return jsx("p", { children: [a, name] }); }
function PickPart({ name }) { const { b } = makeBox(), a = b * 2; return jsx("p", { children: [a, name] }); }
function Index({ name }) { const x = make(), a = [1, 2, 3].indexOf(3, x); return jsx("p", { children: [a, name] }); }
function Tagged({ name }) { const x = tag`a`, a = x.a; return jsx("p", { children: [a, name] }); }
function Kind({ name }) { const x = make(), a = typeof x; return jsx("p", { children: [a, name] }); }
[Load, LoadAt, Pick, First, Deep, Spread, Argument, Collect, From, Copy, Attributes, Rest, Add, Less, Equal, Minus, Template, Text, Joined, Key, KeyOf, In, Is, Names, Write, Delete, Under, Update, UpdateAt, Loop, Inner,
  Either, Given, Tested, Shared, Slice, Match, Defined, Iterated, Part, PickPart, Index, Tagged, Kind].forEach((C) => render(C, twice));
