// Every operator, with values that have steps of their own on the way.
function binary(a, b) {
  return [a + b, a - b, a * b, a / b, a % b, a ** b, a << b, a >> b, a >>> b, a & b, a | b, a ^ b, a < b, a > b, a <= b, a >= b, a == b, a != b, a === b, a !== b];
}
function unary(a) { return [+a, -a, ~a, !a, typeof a, void a]; }
function has(k, o) { return k in o; }
function isA(a, b) { return a instanceof b; }
function kinds(a) { return typeof a + typeof notThere + typeof print; }
function logic(a, b) { return [a && b, a || b, a ?? b, a ? 1 : 2, !a || !b]; }
function comma(a) { return (a, a + 1, a + 2); }

const log = [];
function noisy(name, v) { return { valueOf() { log.push("value of " + name); return v; }, toString() { log.push("text of " + name); return String(v); } }; }
function show(x) { print(Array.isArray(x) ? x.map(String).join(" ") : String(x)); }
function attempt(f) { try { show(f()); } catch (e) { print(e.name + ": " + e.message); } print(log.splice(0).join(", ")); }

for (const [a, b] of [[7, 2], ["5", 3], [null, undefined], [-0, 0], [NaN, 1], [true, "1"], [1.5, -2], ["b", "a"]]) attempt(() => binary(a, b));
attempt(() => binary(noisy("a", 3), noisy("b", 4)));
attempt(() => binary(10n, 3n));
attempt(() => binary(1n, 2));
attempt(() => binary(Symbol("s"), 2));
for (const a of [1, "2", null, undefined, {}, "", "x", 0, -0, () => 1]) attempt(() => unary(a));
attempt(() => unary(5n));
attempt(() => unary(noisy("a", 3)));
attempt(() => has("a", { a: 1 })); attempt(() => has("b", { a: 1 })); attempt(() => has("b", "b")); attempt(() => has(noisy("key", "a"), { a: 1 }));
attempt(() => isA([], Array)); attempt(() => isA([], Map)); attempt(() => isA(1, 2)); attempt(() => isA(1, { [Symbol.hasInstance]: (x) => x === 1 }));
for (const a of [1, "", null, undefined, {}, Symbol("q")]) attempt(() => kinds(a));
for (const a of [1, 0, "", "a", null, undefined, NaN, {}, 0n, 1n]) { attempt(() => logic(a, 5)); attempt(() => logic(a, 0)); }
attempt(() => comma(1));
