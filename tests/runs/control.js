// Statements.
function choose(a) { if (a > 10) return "big"; else if (a > 5) { return "middle"; } let r = "small"; if (a < 0) r = "negative"; return r; }
function loops(n) { let s = 1; for (let i = 0; i < n; i++) { if (i === 3) continue; if (i === 7) break; s += i; } let j = n; while (j > 0) { j -= 2; s += 1; } do { s *= 2; } while (s < 10); return s; }
function labels(n) { let s = ""; outer: for (let i = 0; i < n; i++) { for (let j = 0; j < n; j++) { if (j === 2) continue outer; if (i === 2) break outer; s += i + "" + j + " "; } } block: { if (n > 2) break block; s += "end"; } return s; }
function cases(x) { let s = ""; switch (x) { case 1: s += "one "; case 2: s += "two "; break; default: s += "other "; case "a": s += "a "; break; case 3: return "three"; } return s; }
function casesOnly(x) { switch (x) { case 1: return "one"; } return "none"; }
function keys(o) { const r = []; for (const k in o) { if (k === "skip") continue; r.push(k); } return r; }
function empty() {}
function scopes(a) { const x = 1; { const x = 2; a += x; } { let x = 3; a += x; } return a + x; }
function fresh(xs) { const r = []; for (let i = 0; i < xs.length; i++) { const x = xs[i]; r.push(() => x * 10); } return r.map((f) => f()); }
function vars(a) { if (a) { var x = 1; } for (var i = 0; i < 2; i++) { var y = i; } return [x, y, i]; }
function change(a) { a = a + 1; const f = () => { a = a * 2; }; f(); f(); return a; }
function nestedTry(f) { let s = ""; try { try { f(); } catch (e) { s += "inner " + e; f(); } } catch (e) { s += " outer " + e; } return s; }
function inLoop(xs, f) { let n = 0; for (let i = 0; i < xs.length; i++) { try { n += f(xs[i]); } catch (e) { n += 100; continue; } n += 1; } return n; }

function show(x) { return Array.isArray(x) ? "[" + x.map(show).join(" ") + "]" : String(x); }
function attempt(f) { try { print(show(f())); } catch (e) { print(e.name + ": " + e.message); } }
for (const a of [20, 7, 3, -1, NaN]) attempt(() => choose(a));
for (const a of [0, 2, 5, 9]) { attempt(() => loops(a)); attempt(() => labels(a)); }
for (const a of [1, 2, 3, "a", "b", NaN, "1"]) { attempt(() => cases(a)); attempt(() => casesOnly(a)); }
attempt(() => keys({ a: 1, skip: 2, b: 3 })); attempt(() => keys(null)); attempt(() => keys([5, 6])); attempt(() => keys("ab")); attempt(() => keys(Object.create({ z: 1 }, { y: { value: 1, enumerable: true } })));
attempt(() => empty()); attempt(() => scopes(1)); attempt(() => fresh([1, 2, 3])); attempt(() => vars(0)); attempt(() => vars(1)); attempt(() => change(1));
attempt(() => nestedTry(() => { throw 1; })); attempt(() => nestedTry(() => 1)); attempt(() => inLoop([1, 2, 3], (x) => { if (x === 2) throw 1; return x; }));
