"use strict";
// Each instruction with the operands that make a difference to what it does, for `react-compiler-check roles`: whether it changes something that was there, and what its value is.
const show = (x, d = 3) => typeof x === "function" ? "function " + x.name : typeof x === "symbol" ? x.toString() : typeof x === "bigint" ? x + "n" : Array.isArray(x) ? "[" + x.map((y) => show(y, d - 1)).join(" ") + "]" :
  typeof x === "object" && x !== null ? d ? "{" + Reflect.ownKeys(x).map((k) => String(k) + ":" + show(x[k], d - 1)).join(" ") + "}" : "{}" : Object.is(x, -0) ? "-0" : String(x);
function attempt(f, ...args) { let r; try { r = show(f(...args)); } catch (e) { r = "throws " + (e instanceof Error ? e.name : show(e)); } print(f.name + " " + r); }
const key = Symbol("key");

function literals() { return [undefined, null, true, "a", 1, -0, NaN, /a(b)/gi, `x${1}y${null}`]; }
function operators(a, b) { return [a + b, a - b, a * b, a / b, a % b, a < b, a >= b, a == b, a != b, a === b, a !== b, a & b, a | b, a ^ b, a << b, a >> b, -a, +a, !a, ~a, typeof a, void a]; }
function asks(a) { return ["x" in a, a instanceof Object, a instanceof Array]; }
function texts(a) { return [`${a}`, a + "", "" + [a]]; }
function counts() { let n = 1, m = "2"; const a = n++, b = ++n, c = m--; return [a, b, c, n, m]; }
function captured() { let n = 1; const up = () => { n++; n += 2; return n; }; return [up(), up(), n]; }
function keys(k) { const o = { [k]: 1, [k + "b"]: 2 }; return o; }
function symbols() { const o = { [key]: 1, a: 2 }; o[key] += 1; return [o[key], key in o, o]; }
function methods(x) { const o = { a: x, m() { return x; }, ["n" + x]() { return x; }, f: () => x }; return [o.m(), o["n" + x](), o.f(), o.m.name]; }
function spreadsMethods(a) { const o = { ...a, m() { return 1; }, b: 2 }; return [o.m(), o.b, o.a]; }
function arrays(x) { const a = [x, , x]; a[1] = 2; a.push(3); a.length = 5; a.length = 4; const last = a.pop(); return [a, last, a.length, a.at(0), a.at(-1), a.indexOf(x), a.includes(2), a.join("-"), a.slice(1), a.concat([1])]; }
function callbacks(list) { return [list.map((x) => x + 1), list.filter((x) => x > 1), list.some((x) => x > 1), list.every((x) => x > 1), list.find((x) => x > 1), list.findIndex((x) => x > 1), list.flatMap((x) => [x, x])]; }
function copies(a) { const o = { ...a, z: 1 }; o.y = 2; delete o.z; const b = [...a.list, 0]; return [o, b, Math.max(...a.list)]; }
function patterns(a) { const { x, list, ...rest } = a; return [x, list, rest]; }
function elements(list) { const [first, , third, ...more] = list; return [first, third, more]; }
function strings(s) { const [a, b] = s; return [a, b, s.length, s[1], s.charAt(0), [...s], s.toUpperCase()]; }
function sets(x) { const s = new Set([1]); s.add(x); s.add(x); s.delete(1); const t = new Set(s); t.clear(); return [s.has(x), s.size, t.size, [...s], [...s.values()], [...s.entries()].length]; }
function maps(x) { const m = new Map([["a", 1]]); m.set("b", x); m.set("a", 2); const had = m.delete("b"); return [m.get("a"), m.has("b"), m.size, had, [...m.keys()], [...m]]; }
function weak() { const k = {}, m = new WeakMap(), s = new WeakSet(); m.set(k, 1); s.add(k); const r = [m.get(k), m.has(k), s.has(k)]; m.delete(k); s.delete(k); return [r, m.has(k), s.has(k)]; }
function typed() { const t = new Uint8Array(4); t[0] = 257; t[1] = 2; const u = new Uint16Array(t.buffer); u[1] = 3; return [[...t], u[0], t.length]; }
function views() { const b = new ArrayBuffer(4), v = new DataView(b); v.setInt16(0, 258); return [v.getInt8(0), v.getInt8(1), b.byteLength]; }
function dates() { const d = new Date(0); d.setUTCFullYear(2001); return [d.getTime() > 0, d.getUTCFullYear()]; }
function errors() { const e = new TypeError("no"); e.code = 1; return [e.message, e.code, e.name]; }
function expressions(s) { const r = /(\d)(\w)/g; const first = r.exec(s), last = r.lastIndex, next = r.test(s); return [first && first[1], last, next, s.replace(r, "$2$1")]; }
function properties(o) { o.a = 1; o["b" + 1] = o.a; o.a += 2; o.a++; const had = delete o.b1; return [o.a, had, "b1" in o, o.c?.d, o?.a]; }
function inherited(p) { const o = Object.create(p); o.y = 1; const a = o.x; o.x = 5; return [a, o.y, Object.keys(o)]; }
function named() { const f = function () {}, g = () => {}; f.x = 1; f.prototype.y = 2; return [f.name, g.name, f.x, new f().y]; }
function names(o) { const all = []; for (const k in o) all.push(k); for (const k in "ab") all.push(k); return all; }
function goes(list) { let n = 0; for (const x of list) n = typeof x; return n; }
function constants() { return [Object.keys({ a: 1 }), Object.entries({ a: 1 }), Object.values({ a: 1 }), Object.fromEntries([["a", 1]]), Array.from([1, 2]), Array.from("ab"), Array.of(1), Array.isArray([]), String(1), Number("2"), Boolean(0), parseInt("3x"), Math.PI > 3]; }
function freezes() { const o = { a: [1] }; Object.freeze(o); return [Object.isFrozen(o), o.a.push(2), o]; }
function news(C) { const c = new C(1); c.b = 2; c.add(3); return [c.total, c.b, c instanceof C]; }
function tags() { return String.raw({ raw: ["a", "b"] }, 1); }
function* numbers() { yield 1; yield 2; yield 3; }
function takes() { const [a, b] = numbers(); return [a, b]; }
function takesRest() { const g = numbers(), all = [0, ...g]; return [all, [...g]]; }
function takesSet() { const g = numbers(), s = new Set(g); return [s.size, Math.max(...numbers())]; }

class Sum { #all = []; constructor(x) { this.#all.push(x); } add(x) { this.#all.push(x); return this; } get total() { return this.#all.reduce((a, b) => a + b, 0); } }
attempt(literals); attempt(operators, 7, 2); attempt(operators, "b", "a"); attempt(operators, 7n, 2n); attempt(operators, { valueOf: () => 3 }, [2]); attempt(operators, null, undefined);
attempt(asks, { x: 1 }); attempt(asks, []); attempt(texts, 1); attempt(texts, [1, [2]]); attempt(texts, { toString: () => "t" }); attempt(counts); attempt(captured);
attempt(keys, "a"); attempt(keys, 1); attempt(keys, { toString: () => "k" }); attempt(symbols); attempt(methods, 1); attempt(arrays, 1); attempt(arrays, "x"); attempt(callbacks, [1, 2, 3]);
attempt(spreadsMethods, { a: 1 }); attempt(copies, { a: 1, list: [1, 2] }); attempt(patterns, { x: 1, list: [1, 2], y: 3 }); attempt(elements, [1, 2]); attempt(elements, new Set([1, 2, 3, 4])); attempt(elements, "abcd"); attempt(strings, "abc"); attempt(sets, {}); attempt(sets, 1);
attempt(maps, {}); attempt(weak); attempt(typed); attempt(views); attempt(dates); attempt(errors); attempt(expressions, "1a2b3c"); attempt(properties, {}); attempt(properties, []); attempt(inherited, { get x() { return this.y; }, set x(v) { this.y = v; } }); attempt(named);
attempt(names, { a: 1, b: 2 }); attempt(names, null); attempt(goes, [1, 2]); attempt(goes, "ab"); attempt(goes, new Set([1])); attempt(constants); attempt(freezes);
attempt(news, Sum); attempt(tags); attempt(takes); attempt(takesRest); attempt(takesSet);
