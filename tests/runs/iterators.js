// What a loop over an iterator asks of it, and when it closes it. Functions with such a loop are left alone.
const log = [];
const closable = (n) => ({ [Symbol.iterator]() { let i = 0; return { next() { log.push("next"); return { done: i >= n, value: i++ }; }, return() { log.push("return"); return {}; } }; } });
function all(xs) { let s = 0; for (const x of xs) s += x; return s; }
function breaks(xs) { for (const x of xs) { if (x === 1) break; } return "done"; }
function returns(xs) { for (const x of xs) { if (x === 1) return x; } return "none"; }
function throwsIn(xs, f) { for (const x of xs) { f(x); } return "done"; }
// These are not: a pattern closes its iterator itself, and a spread never does.
function first(xs) { const [a, , b] = xs; return [a, b]; }
function spread(xs) { return [...xs, 1].length; }
function rest(xs) { const [a, ...b] = xs; return [a, b.length]; }
function keys(o) { const r = []; for (const k in o) { if (k === "c") break; r.push(k); } return r; }

function attempt(f) { try { print(String(f())); } catch (e) { print("threw " + e); } print(log.splice(0).join(", ")); }
attempt(() => all(closable(3))); attempt(() => breaks(closable(3))); attempt(() => returns(closable(3))); attempt(() => throwsIn(closable(3), (x) => { if (x === 1) throw "x"; }));
attempt(() => first(closable(5))); attempt(() => first(closable(1))); attempt(() => spread(closable(2))); attempt(() => rest(closable(3))); attempt(() => keys({ a: 1, b: 2, c: 3, d: 4 }));
