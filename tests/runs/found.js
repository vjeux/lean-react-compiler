// What the random functions found (`react-compiler-check random`), each as small as it gets.
"use strict";
var ga = { from: "outside" }, gb = 2;
const log = [];
const show = (x) => typeof x === "function" ? `function ${x.name}/${x.length}` : typeof x === "object" && x !== null ? "{" + Object.keys(x).map((k) => k + ":" + show(x[k])).join(" ") + "}" : String(x);
function see(x) { log.push(show(x)); return x; }
function K(k) { return { toString() { log.push("key " + k); return k; } }; }

// The variable of a loop is there for the object, too, and has no value yet.
function loopObject(p) { const r = []; for (const ga in { p, ...ga }) { r.push(ga); } return r; }
function loopClosure(p) { const r = []; for (const ga in { k: see(() => ga) }) { r.push(ga); } return r; }
// A pattern writes its variables one after the other, each default after those before it.
function samePart(p, q) { ({ b: q = true, b: q, k: q } = p); return q; }
function laterPart(p, x, y) { ({ a: x = y, b: y } = p); return [x, y]; }
// A key becomes text after the spread before it.
function keyAfterSpread(p, k) { return { ...p, [k](a) { return a; } }; }
// Parameters get their values one after the other, and don't see what the body declares.
function laterParameter(a = b, b) { return [a, b]; }
function bodyVariable(f = () => gb) { var gb = 7; return [f(), gb]; }
function sameParameter(a, f = () => a) { var a = 7; return [f(), a]; }
// The object of a chain that does something itself.
function chainOfUpdate(q) { return (q[K("k")] &&= 1)?.a.a; }
function chainOfPattern(p) { return ({ a: gb } = p)?.a.k; }
// A key stands where it becomes text.
function keyThenPattern(p, q) { return { [K("a")]: q, [K("k")]: see(1), k: ({ m: gb } = p), b: !q }; }
// A variable can't be written before its declaration, and not only read.
function writtenEarly() { for (let i = 0; i < 1; i++) { if ({ b: c } = 2) see(1); let c; } return 1; }
function updatedEarly() { c++; let c = 1; return c; }
function loopsEarly(p) { for (c in p) see(c); let c = 1; return c; }
function typeofEarly() { const t = typeof c; let c = 1; return [t, c]; }
function laterBlock(p) { let c = 0; { c = 5; } { if (p) { c = 1; } let d = c; c = d + 1; } return c; }
// A variable that has no value yet is read for that alone.
function readEarly() { const f = () => { c; }; see(1); f(); let c = 1; c = 2; return f; }
function outsideAlone() { nowhere; return 1; }
// A function under a computed key gets its name from there, but not behind a comma.
function namedByKey() { const o = { [K("a")]: (0, (b) => null) }; return o.a; }
// A function declaration is a variable.
function writtenFunction(p) { const r = []; function f() {} ({ m: f } = p); r.push(f); for (f in p) r.push(f); return r; }
// A block of `catch` can't declare the name of its variable.
function nameInCatch(p) { try { p.m.k; } catch (x) { { const x = see(1); return x; } } return 2; }
// Nobody uses `f`, but its name can be seen, and what it captures is still captured.
function unusedFunctions(p) { const f = (a) => p; const g = function () { let k = p; return 1; }; return p; }
// A variable that isn't there is an error also when it's the last part of an expression that nobody uses.
function unusedParts(p) { p, Math; p, missing; return p; }
// In a `try` each instruction has a block of its own.
function inTry(r) { try { see((Math) ?? (r)); see((void 0) && (r)); return ga.m?.(r); } catch (e) { return 1; } }
// The rest of a pattern writes a variable that a default before it reads.
function defaultBeforeRest(p, r) { let a; ({ m: a = p, ...p } = r); return [a, p]; }
function defaultBeforeCopy(r) { const { m = see(1), ...p } = r; return [m, p]; }

// `-0` is a constant. Where nobody uses it, it does nothing.
function unusedConstant(p) { let r; if (p) { r = 1; } else { const n = -0; r = 2; } return [r, 1 / -0, -5, -0.5]; }
// The value of a template is text. What is text becomes no other one in the next template, and everything else becomes text once for each place.
function textOnce(p, q) { const a = `${p}-`; return [`${a}${q}`, `${`${p}`}`, `${p}${q}${p}`, `${a}${q}${a}`]; }

// What a part of an object does before the method after it.
function beforeMethod(p, q) { return [{ b: see(1), ...{ m: q, k: p } = { m: q, k: 3 }, k(x) { return p; } }, { [(ga = p, "n")]() { return q; } }, p, q]; }
// The value of an assignment is read after the assignment, also where the next value is done right after that.
function beforeName(p) { let a; return [see(1), { k: a = 2 } = p, gb, a]; }
// A function in the same declaration sees the variables before and after it.
function togetherEarly(p) { const a = see(p), f = () => [a, b], b = f.length; let c = f(), g = () => c; c = [g()[1], b]; return [f(), g()]; }
function togetherTooEarly() { const f = () => a, g = f(), a = 1; return g; }

function attempt(f) { ga = { from: "outside" }; gb = 2; try { log.push("gives " + show(f())); } catch (e) { log.push("throws " + e.name); } print(log.splice(0).join(", ") + " | " + show(ga) + " " + show(gb)); }
attempt(() => loopObject(1)); attempt(() => loopClosure(1));
attempt(() => samePart({ b: void 0, k: 1 }, 2)); attempt(() => samePart({}, 2)); attempt(() => laterPart({ b: 1 }, 2, 3)); attempt(() => laterPart({ a: 0, b: 1 }, 2, 3));
attempt(() => keyAfterSpread({ get a() { return see(1); } }, K("k")));
attempt(() => laterParameter(void 0, 1)); attempt(() => laterParameter(2, 1)); attempt(() => bodyVariable()); attempt(() => sameParameter(1));
attempt(() => chainOfUpdate({ k: { a: { a: 5 } } })); attempt(() => chainOfUpdate({})); attempt(() => chainOfUpdate({ k: 3 }));
attempt(() => chainOfPattern({ a: { k: 1 } })); attempt(() => chainOfPattern({ a: 1 }));
attempt(writtenEarly); attempt(updatedEarly); attempt(() => loopsEarly({ a: 1 })); attempt(typeofEarly); attempt(() => laterBlock(true)); attempt(() => laterBlock(false));
attempt(() => keyThenPattern({ m: 4 }, 5)); attempt(() => readEarly()); attempt(() => outsideAlone()); attempt(() => namedByKey());
attempt(() => nameInCatch({})); attempt(() => nameInCatch({ m: 1 })); attempt(() => unusedFunctions(1)); attempt(() => unusedParts(1));
attempt(() => defaultBeforeRest(1, { k: 2 })); attempt(() => defaultBeforeCopy({ get k() { return see(2); } }));
attempt(() => beforeMethod(1, 2)); attempt(() => beforeName({ k: 3 })); attempt(() => beforeName({})); attempt(() => togetherEarly(4)); attempt(togetherTooEarly);
attempt(() => unusedConstant(1)); attempt(() => unusedConstant(0)); attempt(() => textOnce(K("p"), K("q"))); attempt(() => textOnce(1, null)); attempt(() => textOnce(1, Symbol()));
attempt(() => writtenFunction({ m: 1, n: 2 })); attempt(() => inTry(3)); attempt(() => { ga = { m(x) { return see(x); } }; return inTry(3); });
