// Calls of all kinds, and the objects that functions are.
function call(f, a, b) { return f(a, b); }
function spread(f, xs, b) { return f(...xs, b, ...xs); }
function method(o, x) { return o.m(x); }
function methodAt(o, k, x) { return o[k](x); }
function methodSpread(o, xs) { return o.m(...xs); }
function make(C, x) { return new C(x); }
function makeSpread(C, xs) { return new C(...xs, 1); }
function inner(x) { const f = (y) => x + y; const g = function (y) { return f(y) * 2; }; function h(y) { return g(y) + f(y); } return [f(1), g(2), h(3)]; }
function names() { const arrow = () => 1; let fn = function () {}; fn = () => 2; const o = { m: () => 1, n() {}, ["o"]: 1, p: function () {}, q: function named() {} }; function decl(a, b = 1, ...c) {} return [arrow, fn, o.m, o.n, o.p, o.q, decl]; }
function rest(a, ...b) { return [a, b.length, b]; }
function defaults(a = 1, b = a + 1, { c = 3, d: [e = 4] = [] } = {}) { return [a, b, c, e]; }
function counter() { let n = 0; return { up() { n += 1; return n; }, down: () => --n, get: () => n }; }
function later() { const first = () => second() + 1; const second = () => 1; return first(); }
function recursive(n) { function f(k) { return k < 2 ? 1 : k * f(k - 1); } return f(n); }
function early() { const r = before(1); function before(x) { return x + after(); } function after() { return 10; } return r; }
function throws(x) { if (x) throw new TypeError("no " + x); return 1; }
function caught(f) { try { return f(); } catch (e) { return "caught " + e.message; } }
// A method is a function of its own: it has its own variables, and can be the only one that writes one of the function around it.
function methodWrites(k) { let x = 2; const o = { m(k) { if (k) x = 4; return k; } }; const r = o.m(!k); return [x, r, k]; }
function methodLater() { const o = { m() { return second + 1; } }; const second = 1; return o.m(); }
function methodOwn(x) { const o = { m(y) { var x = y * 2; let z = x; { let z = 5; x += z; } return x + z; }, ["n"](x) { return { o() { return x; } }; } }; return [o.m(3), o.n(1).o(), x]; }
function caughtDeep(f) { let r = "none"; try { r = f(1); r = r + f(2); } catch { r = r + " and then not"; } return r; }

const log = [];
function show(x) { return typeof x === "function" ? `${x.name}/${x.length}/${"prototype" in x}` : Array.isArray(x) ? "[" + x.map(show).join(" ") + "]" : typeof x === "object" && x ? JSON.stringify(x) : String(x); }
function attempt(f) { try { print(show(f())); } catch (e) { print(e.name + ": " + e.message); } print(log.splice(0).join(", ")); }

attempt(() => call((a, b) => a - b, 5, 3)); attempt(() => call(1)); attempt(() => call(undefined)); attempt(() => call(function () { "use strict"; return this === undefined; })); attempt(() => call(Math.max, 1, 2));
attempt(() => spread((...a) => a.length + ":" + a, [1, 2], 3)); attempt(() => spread(Math.max, new Set([4, 9]), 3)); attempt(() => spread(Math.max, 5, 3));
attempt(() => spread((...a) => a, { [Symbol.iterator]() { log.push("iterator"); let i = 0; return { next() { log.push("next"); return { done: i++ > 1, value: i }; } }; } }, 0));
attempt(() => method({ m(x) { return [this.v, x]; }, v: 7 }, 1)); attempt(() => method({}, 1)); attempt(() => method(null, 1)); attempt(() => method("abc", 1));
attempt(() => methodAt([1, 2, 3], "indexOf", 2)); attempt(() => methodAt({}, "x", 2)); attempt(() => methodSpread({ m: Math.max }, [1, 5]));
attempt(() => make(Array, 3)); attempt(() => make(function (x) { this.x = x; }, 3)); attempt(() => make((x) => x, 3)); attempt(() => make(1)); attempt(() => makeSpread(Array, [5, 6]));
attempt(() => inner(10)); attempt(() => names()); attempt(() => rest()); attempt(() => rest(1)); attempt(() => rest(1, 2, 3));
attempt(() => defaults()); attempt(() => defaults(5, undefined, { c: null, d: [7] })); attempt(() => defaults(1, 2, null)); attempt(() => defaults(1, 2, { d: 5 }));
attempt(() => { const c = counter(), d = counter(); return [c.up(), c.up(), c.down(), d.up(), c.get(), d.get()]; });
attempt(() => methodWrites(true)); attempt(() => methodWrites(false)); attempt(() => methodLater()); attempt(() => methodOwn(7));
attempt(() => later()); attempt(() => recursive(5)); attempt(() => early()); attempt(() => throws(0)); attempt(() => throws(1));
attempt(() => caught(() => 1)); attempt(() => caught(() => { throw new Error("x"); })); attempt(() => caught(1)); attempt(() => caughtDeep((n) => { if (n === 2) throw 1; return "one"; }));
attempt(() => { const [f, , m, n] = names(); return [f === names()[0], Object.getOwnPropertyNames(f).join(), Object.getOwnPropertyNames(n).join(), new names.constructor("return 1")()]; });
