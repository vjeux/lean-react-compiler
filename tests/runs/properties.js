// Reading, writing and deleting properties, and in which order things happen.
function read(o) { return o.a; }
function readAt(o, k) { return o[k]; }
function readDeep(o) { return o.a.b[0].c; }
function write(o, v) { o.a = v; return o.a; }
function writeAt(o, k, v) { return (o[k] = v); }
function add(o, k) { o.n += 2; o[k] += 1; o[k] *= 3; return o.n; }
function count(o, k) { return [o.n++, ++o.n, o[k]--, --o[k]]; }
function remove(o, k) { return [delete o.a, delete o[k]]; }
function order(o, k, v) { o().x = v(); o()[k()] = v(); return o()[k()]; }
function chain(o) { return [o?.a, o?.a?.b, o?.a.b, o.f?.(1), o.g?.b.c.d, o?.["a"]]; }
function chainCall(o, k) { return [o?.f(1), o.f?.(2), o?.[k]?.(3), o.h?.f(4).x]; }

const log = [];
function show(x) { return typeof x === "function" ? "function" : Array.isArray(x) ? "[" + x.map(show).join(" ") + "]" : typeof x === "object" && x ? JSON.stringify(x) : String(x); }
function attempt(f) { try { print(show(f())); } catch (e) { print(e.name + ": " + e.message); } print(log.splice(0).join(", ")); }
const watched = (name, o) => new Proxy(o, {
  get(t, k, r) { log.push("get " + name + "." + String(k)); return Reflect.get(t, k, r); },
  set(t, k, v, r) { log.push("set " + name + "." + String(k)); return Reflect.set(t, k, v, r); },
  has(t, k) { log.push("has " + name + "." + String(k)); return Reflect.has(t, k); },
  deleteProperty(t, k) { log.push("delete " + name + "." + String(k)); return Reflect.deleteProperty(t, k); },
});
const key = (k) => ({ toString() { log.push("key " + k); return k; } });

attempt(() => read({ a: 1 })); attempt(() => read("abc")); attempt(() => read(null)); attempt(() => read(undefined)); attempt(() => read({ get a() { log.push("getter"); return 2; } }));
attempt(() => readAt([1, 2, 3], 1)); attempt(() => readAt("abc", 1)); attempt(() => readAt({ x: 1 }, key("x"))); attempt(() => readAt(null, key("x"))); attempt(() => readAt({}, Symbol.iterator));
attempt(() => readDeep({ a: { b: [{ c: 4 }] } })); attempt(() => readDeep({ a: {} }));
attempt(() => write({}, 1)); attempt(() => write(watched("o", {}), 1)); attempt(() => write(null, 1)); attempt(() => write(Object.freeze({ a: 1 }), 2)); attempt(() => write({ set a(v) { log.push("setter " + v); } }, 3));
attempt(() => writeAt({}, key("x"), 1)); attempt(() => writeAt([], 2, 1)); attempt(() => writeAt(null, key("x"), 1));
attempt(() => add({ n: 1, m: 2 }, "m")); attempt(() => add(watched("o", { n: 1, m: 2 }), key("m"))); attempt(() => add({ n: "a" }, "n")); attempt(() => add({ n: 1n }, "n"));
attempt(() => count({ n: 1, m: 5 }, "m")); attempt(() => count(watched("o", { n: "3", m: 5n }), key("m"))); attempt(() => count({}, "m"));
attempt(() => remove({ a: 1, b: 2 }, "b")); attempt(() => remove(watched("o", { a: 1 }), key("b"))); attempt(() => remove(Object.freeze({ a: 1 }), "b")); attempt(() => remove(null, "b"));
attempt(() => order(() => (log.push("object"), {}), () => (log.push("key"), "k"), () => (log.push("value"), 1)));
attempt(() => order(() => (log.push("object"), null), () => (log.push("key"), "k"), () => (log.push("value"), 1)));
for (const o of [{}, { a: null }, { a: { b: 1 } }, { a: 1, f: (x) => x, g: { b: { c: {} } } }]) attempt(() => chain(o));
attempt(() => chain(watched("o", { a: { b: 1 }, f() { return this === undefined; } })));
attempt(() => chainCall({ n: 5, f(x) { return this.n + x; } }, "f")); attempt(() => chainCall({}, "f")); attempt(() => chainCall({ f: 1 }, "f")); attempt(() => chainCall({ n: 1, f(x) { return this.n + x; }, h: { f: () => ({ x: 9 }) } }, "q"));
