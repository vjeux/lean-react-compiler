// Which variable a name stands for.
function outsideOfBlock() { let r = []; { const Map = "mine"; r.push(Map); } r.push(typeof Map); for (let Set = 0; Set < 1; Set++) r.push(Set); r.push(typeof Set); return r; }
function outsideOfFunction(Date) { const f = (Date) => Date + 1; const g = function (Error) { return typeof Error; }; return [Date, f(1), g(1), typeof Error, typeof Math]; }
function caughtName(f) { try { f(); } catch (Math) { return [String(Math), typeof Math]; } return typeof Math; }
function shadows(x) { let y = x; { let x = y + 1; { let x = y + 2; y = x; } y = y * x; } return [x, y]; }
function sameNames(a) { const f = (a) => (a) => a; const g = (b) => a + b; { const a = 10; return [f(1)(2), g(3), a]; } }
function twoLoops(n) { let s = 0; for (let i = 0; i < n; i++) s += i; for (let i = n; i > 0; i--) s = s * 2 + i; for (const i of [1, 2]) s += i; return s; }
function variable(x) { if (x) { var v = 1; } else { v = 2; } var v; return v; }
function strictBlock() { "use strict"; { function k() { return 1; } } return typeof k; }
function callsOuter(x) { const inner = () => later(x); function later(y) { return y ? helper(y) : "none"; } return inner(); }
function helper(y) { return "helped " + y; }
// These are left alone, each for its own reason.
function usesArguments() { return arguments.length; }
function usesEval(x) { return eval("x + 1"); }
function sloppyBlock() { { function g() { return 1; } } return typeof g; }

const show = (x) => Array.isArray(x) ? "[" + x.map(show).join(" ") + "]" : String(x);
function attempt(f) { try { print(show(f())); } catch (e) { print(e.name + ": " + e.message); } }
attempt(outsideOfBlock); attempt(() => outsideOfFunction(5)); attempt(() => caughtName(() => { throw "x"; })); attempt(() => caughtName(() => 1));
attempt(() => shadows(2)); attempt(() => sameNames(7)); attempt(() => twoLoops(4)); attempt(() => variable(true)); attempt(() => variable(false)); attempt(strictBlock);
attempt(() => callsOuter(0)); attempt(() => callsOuter(3)); attempt(() => usesArguments(1, 2)); attempt(() => usesEval(1)); attempt(sloppyBlock);
