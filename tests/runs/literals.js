// Objects, arrays, templates and patterns.
function object(a, b) { return { a, b: b, "c-d": 1, 5: 2, ["x" + a]: 3, [b]: 4 }; }
function objectSpread(a, b) { return { x: 1, ...a, y: 2, ...b }; }
function spreadThenCall(a, f) { return { ...a, x: f("x"), ...a, y: f("y") }; }
function proto(p) { return { __proto__: p, a: 1 }; }
function notProto(p) { const __proto__ = p; return [{ __proto__ }, { ["__proto__"]: p }, { "__proto__": p }]; }
function array(a, b) { return [a, , b, ...b, , 1]; }
function holes() { return [, 1, , ,]; }
function template(a, b) { return `x${a}y${b}z`; }
function templateOrder(a, f) { return `${a} ${f()}`; }
function regex(s) { return [/a+/gi.test(s), s.replace(/(b)/, "[$1]"), /[/]\/x/.source]; }
function numbers() { return [0, 1.5, 1e21, 0.1, 5e-324, 1.7976931348623157e308, 0xff, 1_000]; }
function take({ a, b: { c, d } = {}, ...others }) { return [a, c, d, others]; }
function takeArray([a, , b = 2, ...c]) { return [a, b, c]; }
function swap(a, b) { [a, b] = [b, a]; return [a, b]; }
function assign(o) { let a, b; ({ a, b = 5 } = o); return [a, b]; }
function assignTo(o, v) { ({ a: o.x, b: o["y"] } = v); return o; }
function nested({ a: { b: { c } } }) { return c; }

const log = [];
function show(x) { return Array.isArray(x) ? "[" + Array.from({ length: x.length }, (_, i) => i in x ? show(x[i]) : "-").join(" ") + "]" : typeof x === "object" && x ? "{" + Reflect.ownKeys(x).map((k) => String(k) + ":" + show(x[k])).join(" ") + "}" : Object.is(x, -0) ? "-0" : String(x); }
function attempt(f) { try { print(show(f())); } catch (e) { print(e.name + ": " + e.message); } print(log.splice(0).join(", ")); }
const watched = (name, o) => new Proxy(o, {
  get(t, k, r) { log.push("get " + name + "." + String(k)); return Reflect.get(t, k, r); },
  ownKeys(t) { log.push("keys " + name); return Reflect.ownKeys(t); },
  getOwnPropertyDescriptor(t, k) { log.push("property " + name + "." + String(k)); return Reflect.getOwnPropertyDescriptor(t, k); },
});
const key = (k) => ({ toString() { log.push("key " + k); return k; } });

attempt(() => object(1, 2)); attempt(() => object("q", key("k"))); attempt(() => object(1, Symbol("s")));
attempt(() => objectSpread({ x: 2, z: 3 }, null)); attempt(() => objectSpread(watched("a", { p: 1, y: 5 }), watched("b", { q: 1 }))); attempt(() => objectSpread("ab", [1]));
attempt(() => spreadThenCall(watched("a", { x: 1, z: 2 }), (n) => (log.push("call " + n), n)));
attempt(() => { const p = { z: 1 }; return [Object.getPrototypeOf(proto(p)) === p, proto(1), Object.getPrototypeOf(proto(null))]; });
attempt(() => notProto({ z: 1 })); attempt(() => array(1, [2, 3])); attempt(() => array(1, 5)); attempt(() => array(1, "ab")); attempt(() => holes());
attempt(() => template(1, null)); attempt(() => template(key("a"), key("b"))); attempt(() => template(Symbol("s"), key("b"))); attempt(() => templateOrder(key("a"), () => (log.push("call"), 1)));
attempt(() => regex("xaab")); attempt(() => numbers());
attempt(() => take({ a: 1, b: { c: 2 }, e: 5, f: 6 })); attempt(() => take(watched("o", { a: 1, z: 2 }))); attempt(() => take(null)); attempt(() => take(5)); attempt(() => take({ b: null }));
attempt(() => takeArray([1, 2, undefined, 4, 5])); attempt(() => takeArray("ab")); attempt(() => takeArray(5)); attempt(() => takeArray([]));
attempt(() => takeArray({ [Symbol.iterator]() { let i = 0; return { next() { log.push("next"); return { done: false, value: i++ }; }, return() { log.push("return"); return {}; } }; } }.x ?? []));
attempt(() => swap(1, 2)); attempt(() => assign({ a: 1 })); attempt(() => assign(watched("o", { b: 2 }))); attempt(() => assignTo({}, { a: 1, b: 2 })); attempt(() => nested({ a: { b: { c: 3 } } })); attempt(() => nested({ a: {} }));
