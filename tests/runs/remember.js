"use strict";
// Components that remember blocks, each rendered several times. What is shown has to be the same as without a cache. A script has no imports, so these functions stand for React: it gives
// the caches in the order in which a render asks for them, and all places of a new one have the same in them.
let caches = [], next = 0, states = [], nextState = 0;
function _c(n) { if (next === caches.length) caches.push(Array(n).fill(caches)); return caches[next++]; }
function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
function useState(x) { const i = nextState++; if (!(i in states)) states[i] = typeof x === "function" ? x() : x; return [states[i], (y) => { states[i] = typeof y === "function" ? y(states[i]) : y; }]; }
function jsx(type, props, key) { return { type, props, key }; }
const jsxs = jsx;
const show = (x) => x === null || x === undefined || typeof x === "boolean" ? "" : Array.isArray(x) ? x.map(show).join("") : typeof x === "object" ?
  typeof x.type === "function" ? show(x.type(x.props)) : "<" + x.type + Object.keys(x.props).filter((k) => k !== "children").map((k) => " " + k + "=" + (typeof x.props[k] === "function" ? "f" : String(x.props[k]))).join("") + ">" + show(x.props.children) + "</>" :
  Object.is(x, -0) ? "-0" : String(x);
// `events` are done with what was shown, and then it's rendered again.
function render(C, list, events = () => {}) {
  caches = []; states = [];
  const out = [];
  for (const props of list) {
    next = 0; nextState = 0;
    try { const x = C(props); out.push(show(x)); events(x, props); } catch (e) { out.push("throws " + e.name); }
  }
  print(C.name + " " + out.join(" | "));
}

function Box({ a, b }) { const box = [a, b]; return jsx("p", { children: box }); }
render(Box, [{ a: 1, b: 2 }, { a: 1, b: 2 }, { a: 2, b: 2 }, { a: 2, b: 3 }]);

// `===` takes these for the same, and no others.
function Zero({ x }) { const box = { x }; return jsx("p", { children: 1 / box.x }); }
render(Zero, [{ x: 0 }, { x: -0 }, { x: -0 }, { x: 0 }, { x: NaN }, { x: NaN }, { x: 1n }, { x: "0" }]);

function Counter({ step }) { const [n, set] = useState(0); return jsx("button", { onClick: () => set((m) => m + step), children: n }); }
render(Counter, [{ step: 1 }, { step: 1 }, { step: 5 }, { step: 5 }], (x) => x.props.onClick());

function Names({ items, title = "Names" }) {
  const left = items.filter((i) => !i.done);
  return jsxs("ul", { title, children: [items.map((i) => jsx("li", { children: i.name }, i.name)), left.length > 0 && jsxs("b", { children: [left.length, " left"] })] });
}
const some = [{ name: "a", done: true }, { name: "b" }], more = [...some, { name: "c" }];
render(Names, [{ items: some }, { items: some }, { items: more }, { items: more, title: "All" }, { items: some.slice(0, 1), title: "All" }]);

// A block that is only there sometimes, and a variable that it writes.
function Maybe({ a, b }) {
  let text = "none";
  if (a) { const parts = [a, b]; text = jsx("i", { children: parts }); }
  return jsx("p", { children: text });
}
render(Maybe, [{ a: 1, b: 2 }, { a: 0, b: 2 }, { a: 1, b: 2 }, { a: 1, b: 3 }, { a: null, b: 3 }]);

// It ends in a block.
function Early({ a, b }) {
  const parts = [];
  if (!a) return jsx("i", { children: b });
  parts.push(a);
  return jsx("p", { children: parts });
}
render(Early, [{ a: 0, b: 1 }, { a: 0, b: 2 }, { a: 1, b: 2 }, { a: 1, b: 2 }, { a: 0, b: 2 }]);

// An object that several instructions make together.
function Together({ a, b }) {
  const o = { a }, l = [o];
  o.b = b;
  l.push(b);
  return jsx("p", { title: o.b, children: [l[0].a, l[1]] });
}
render(Together, [{ a: 1, b: 2 }, { a: 1, b: 2 }, { a: 1, b: 3 }, { a: 4, b: 3 }]);

// Something in a block throws, and the next time it doesn't.
function Throws({ x }) { const name = [x.name]; return jsx("p", { children: name }); }
render(Throws, [{ x: { name: "a" } }, { x: null }, { x: { name: "a" } }, { x: null }]);

// What a component depends on can be the very value that an empty cache has.
function Anything({ x }) { const box = [x === caches, 1]; return jsx("p", { children: [String(box[0]), jsx("i", { children: typeof x })] }); }
render(Anything, [{ x: 1 }, { x: 1 }]); { caches = []; render(Anything, [{ x: undefined }, { x: undefined }]); }

// Hooks of its own, each with a cache.
function useList(n) { const list = []; for (let i = 0; i < n; i++) list.push(i * n); const [first] = useState(n); return { list, first }; }
function Two({ n, m }) { const a = useList(n), b = useList(m); return jsxs("p", { children: [a.list, b.list, a.first, b.first] }); }
render(Two, [{ n: 1, m: 2 }, { n: 2, m: 2 }, { n: 2, m: 3 }, { n: 2, m: 3 }]);

// A block that ends the function early, so that what it returns is remembered, too.
function Late({ a, b }) {
  const parts = [a];
  if (b) { parts.push(b); return parts; }
  parts.push("no b");
  return parts.concat(1);
}
render(Late, [{ a: 1, b: 2 }, { a: 1, b: 2 }, { a: 1, b: 0 }, { a: 1, b: 0 }, { a: 2, b: 0 }]);

// The rest of an object is a new object, and the block writes variables that are declared outside of it.
function Rest({ kind, ...props }) { const [first, ...others] = [props.x, props.y]; return jsx(kind, { ...props, children: [first, others] }); }
render(Rest, [{ kind: "b", x: 1, y: 2 }, { kind: "b", x: 1, y: 3 }, { kind: "i", x: 1, y: 3 }]);

// Blocks in both parts of a `try`, which are read in another order.
function Tries({ x }) { try { const name = [x.name]; return jsx("p", { children: name }); } catch { return jsx("i", { children: "nothing" }); } }
render(Tries, [{ x: { name: "a" } }, { x: null }, { x: null }, { x: { name: "b" } }]);

// A variable that a function captures and that is written later. What gives it isn't remembered, and the rest is.
function Later({ a, b }) {
  let n = 0;
  const get = () => n;
  n = a;
  const list = [a, b];
  return jsxs("p", { children: [jsx("i", { children: list }), get(), n] });
}
render(Later, [{ a: 1, b: 2 }, { a: 1, b: 2 }, { a: 3, b: 2 }]);

// A parameter is a part of what a block gives.
function useText(x, y) { const isLong = [x].length > y.n; return [useState(x)[0], [x, isLong]]; }
function Texts(props) { const [a, b] = useText(props.x, props); return jsx("p", { children: [a, b[0], String(b[1])] }); }
render(Texts, [{ x: "a", n: 0 }, { x: "b", n: 0 }, { x: "b", n: 3 }]);

// Components that are called like functions. They ask for no cache, since the other one would get it when one of them is skipped.
function First({ x }) { return jsx("b", { children: ["first ", x] }); }
function Second({ y }) { return jsx("i", { children: ["second ", y] }); }
function Both({ x, y }) { const a = First({ x }), b = Second({ y }); return jsx("p", { children: [a, b] }); }
render(Both, [{ x: 5, y: 1 }, { x: 5, y: 5 }, { x: 6, y: 5 }]);
// One of these has a hook, and has to be called in every render.
function Third({ x }) { const [first] = useState(x); return jsx("b", { children: ["third ", first] }); }
function Around({ y }) { return jsx("i", { children: Third({ x: y }) }); }
function Hidden({ x, y }) { const a = Around({ y }), [b] = useState(x); return jsx("p", { children: [a, b] }); }
render(Hidden, [{ x: 5, y: 1 }, { x: 5, y: 1 }, { x: 6, y: 5 }]);

// A list, and a function that is only for its method.
function Todo({ items: initial, title = "Todo", onSave }) {
  const [items, setItems] = useState(initial);
  const open = items.filter((item) => !item.done);
  const add = (text) => setItems([...items, { text, done: false }]);
  if (!open.length) return jsx("p", { children: "Nothing to do" });
  return jsxs("section", { children: [jsxs("h1", { children: [title, " (", open.length, ")"] }), jsx("button", { onClick: () => { onSave(items); add("more"); }, children: "Save" }),
    jsx("ul", { children: open.map((item) => jsx("li", { children: item.text }, item.text)) })] });
}
// What is within `useMemo` and `useCallback`: one that the blocks remember, one that depends on less than all props, one without an array, and functions for a handler.
function useMemo(f, ds) { const i = nextState++, old = states[i]; if (!old || !ds || ds.some((d, k) => !Object.is(d, old[1][k]))) states[i] = [f(), ds]; return states[i][0]; }
const useCallback = (f, ds) => useMemo(() => f, ds);
function Memo({ items, by }) {
  const sorted = useMemo(() => { const all = [...items]; all.sort((a, b) => (a - b) * by); return all; }, [items, by]);
  return jsx("p", { children: [sorted.join(" "), " of ", items.join(" ")] });
}
render(Memo, [{ items: [3, 1, 2], by: 1 }, { items: [3, 1, 2], by: -1 }, { items: [], by: 0 }, { items: [2], by: 0 }]);
function Parts(props) {
  const sum = useMemo(() => { if (!props.on) return 0; return props.list.a + props.list.b; }, [props.on, props.list.a, props.list.b]);
  const all = useMemo(() => [props.list.a, sum]);
  return jsxs("p", { children: [sum, "/", all.join("-")] });
}
render(Parts, [{ on: true, list: { a: 1, b: 2 } }, { on: true, list: { a: 1, b: 2 } }, { on: false, list: { a: 1, b: 2 } }, { on: true, list: { a: 2, b: 2 } }]);
function Clicks({ step }) {
  const [n, set] = useState(0);
  const add = useCallback(() => set(n + step), [n, step]);
  return jsx("button", { onClick: add, children: n });
}
render(Clicks, [{ step: 1 }, { step: 1 }, { step: 5 }, { step: 0 }, { step: 1 }], (x) => x.props.onClick());

// What is asked for its next part is another one afterwards: an iterator, and a regular expression that looks further.
function FirstOf({ users, title }) { const [first] = users.values(); return jsxs("p", { children: [title, first] }); }
const users = new Map([[1, "Ada"], [2, "Grace"]]);
render(FirstOf, [{ users, title: "a" }, { users, title: "b" }, { users, title: "c" }]);
function Looks({ text, name }) { const re = /a/g, one = re.test(text), two = re.test(text); return jsxs("p", { children: [String(one), String(two), name] }); }
render(Looks, [{ text: "abca", name: "x" }, { text: "abca", name: "y" }, { text: "aa", name: "y" }, { text: "aa", name: "z" }]);
function Letters({ text, name }) { const it = text[Symbol.iterator](), a = it.next().value; return jsxs("p", { children: [a, name, it.next().value] }); }
render(Letters, [{ text: "abca", name: "x" }, { text: "abca", name: "y" }, { text: "aa", name: "y" }]);
// The list of names is remembered as text, and that is a part of another text, which isn't remembered.
function Joined({ things, o, title }) { const all = `${things.map((t) => t.n).join("+")}-${o.n}`; return jsxs("p", { children: [title, all] }); }
const named = [{ n: "a" }, { n: "b" }];
render(Joined, [{ things: named, o: { n: 1 }, title: "x" }, { things: named, o: { n: 2 }, title: "x" }, { things: named, o: { n: 2 }, title: "y" }, { things: [], o: { n: 2 }, title: "y" }]);
// Nobody uses this `-0`.
function Unused({ flag, text }) { let n = 1; if (flag) { n = 2; } else { const m = -0; } return jsxs("p", { children: [text, n] }); }
render(Unused, [{ flag: true, text: "a" }, { flag: false, text: "a" }, { flag: false, text: "b" }]);
// One declaration for several variables, the way that a minifier writes them.
function Minified({ items, by }) {
  const box = { list: items }, read = () => box.list.length, [n, set] = useState(0), last = () => set(n + by), text = `${read()}-${n}`;
  return jsx("button", { onClick: last, children: text });
}
render(Minified, [{ items: [1, 2], by: 1 }, { items: [1, 2], by: 1 }, { items: [1, 2], by: 2 }, { items: [], by: 2 }], (x) => x.props.onClick());

let saved = [];
const save = (items) => saved.push(items.length);
const todo = [{ text: "tea", done: false }, { text: "milk", done: true }];
render(Todo, [{ items: todo, onSave: save }, { items: todo, onSave: save }, { items: todo, onSave: save, title: "All" }], (x, p) => { if (p.title !== "All") x.props.children[1].props.onClick(); });
render(Todo, [{ items: [] }, { items: [] }]);
print(String(saved));
