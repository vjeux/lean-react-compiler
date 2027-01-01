// Plays an app that is made by chance with React DOM and without React (spec 003), and compares after each step what the page shows, which nodes are still those from before, and what the
// effects, listeners and refs have done in which order. Of a difference it prints the smallest case that it finds.
//
//   lake build react-compiler && cd tests/page && npm install && node random.js <first> <count>
//
// `node random.js wrong` puts mistakes into direct/index.js, one at a time, and says whether the first apps find each of them.
const fs = require("fs"), path = require("path");
const { withoutJsx, compiledHere, real, direct } = require("./build.js");

const places = ["update", "insertion", "insertion ends", "layout", "layout ends", "effect", "effect ends", "ref ends", "render", "listener"];

// What one seed stands for. In every second one something is thrown.
function make(seed) {
  let at = seed * 7919 + 1;
  const below = (n) => { at = (at * 1103515245 + 12345) % 2147483648; return Math.floor(at / 65536) % n; }, one = (all) => all[below(all.length)];
  const types = ["item", "item without a key", "around", "two", "list in an element", "fragment", "fragment around a list", "fragment with a key", "leaf", "many", "wrap", "follower", "box",
    "reader", "giver", "given"].concat(seed % 2 ? ["thrower"] : []);
  const tree = (depth) => {
    if (depth <= 0 || !below(5)) return one([null, false, "", "x", "y", 0, 1, true, NaN]);
    if (!below(8)) return list(depth - 1);
    const type = one(types), key = type !== "item without a key" && below(3) ? "k" + below(4) : undefined;
    return { type, key, text: "t" + below(3), inner: type === "many" ? list(depth - 1) : tree(depth - 1), other: type === "two" ? tree(depth - 1) : undefined };
  };
  // No key is there twice.
  const once = (trees) => {
    const keys = new Set();
    return trees.filter((t) => !t || !t.key || !keys.has(t.key) && keys.add(t.key));
  };
  const list = (depth) => once(Array.from({ length: below(6) }, () => tree(depth)));
  // The same with something changed: another order, one more or one less, another text, or something else in it.
  const changed = (t, depth) => {
    if (Array.isArray(t)) {
      const at = below(t.length + 1), rest = t.filter((_, i) => i !== at);
      switch (below(5)) {
        case 0: return rest;
        case 1: return once([...t.slice(0, at), tree(depth), ...t.slice(at)]);
        case 2: return at < t.length ? [...rest.slice(0, below(t.length)), t[at], ...rest.slice(below(t.length))].filter((u, i, all) => all.indexOf(u) === i) : [...t].reverse();
        default: return once(t.map((u, i) => i === at || !below(4) ? changed(u, depth - 1) : u));
      }
    }
    if (!t || typeof t !== "object" || !below(8)) return tree(depth);
    const { type, key, inner } = t;
    if (type.startsWith("fragment") && !below(3)) return one([inner ?? null, [inner ?? null], { ...t, type: "fragment around a list" }, { ...t, type: "fragment with a key", key: "k0" }]);
    switch (below(6)) {
      case 0: return { ...t, text: "t" + below(3) };
      case 1: return key ? { ...t, key: "k" + below(4) } : t;
      case 2: return t.other === undefined ? t : { ...t, other: changed(t.other, depth - 1) };
      default: return inner === undefined ? t : { ...t, inner: changed(inner, depth - 1) };
    }
  };
  // A step is a click on the line, one on any element, a state that is set outside of an event or in one, or a click that comes before such a state is shown.
  const step = () => one(["next", "next", ["click", below(50)], ["set", below(50), below(5), false], ["set", below(50), below(5), true], ["set and click", below(50), below(5)]]);
  const trees = [list(3)];
  while (trees.length < 9) trees.push(below(4) ? changed(trees[trees.length - 1], 3) : list(3));
  return { trees, steps: Array.from({ length: 7 }, step), throws: seed % 2 ? [one(places), below(6)] : [] };
}

function play(script, { trees, steps, throws }) {
  const log = [], setters = [], button = { addEventListener() {}, textContent: "" }, out = [];
  let browser, before = new Map();
  const look = () => {
    const now = new Map(), kept = [];
    (function walk(node) {
      kept.push(before.get(node) ?? "new");
      now.set(node, now.size);
      node.children.forEach(walk);
    })(browser.root);
    before = now;
    out.push([button.textContent, kept.join(" "), log.splice(0).join("\n      ")]);
  };
  // Of each component the newest function that sets its state.
  const SETTERS = { push(s) { const i = setters.findIndex((t) => t[0] === s[0]); if (i < 0) setters.push(s); else setters[i] = s; } };
  const LOG = (x) => { log.push(x); }, REPORT = (error) => LOG(error.message);
  browser = new Function("document", "TREES", "LOG", "SETTERS", "THROWS", "REPORT", script)({ getElementById: () => button }, trees, LOG, SETTERS, throws, REPORT);
  look();
  for (const step of steps) {
    const elements = [], [what, n, k, isEvent] = step;
    (function walk(node) { node.children.forEach((child) => { if (child.nodeType === 1) { elements.push(child); walk(child); } }); })(browser.root);
    if (step === "next") elements.filter((node) => node.attributes.id === "next").forEach(browser.click);
    else if (what === "click" && elements.length) browser.click(elements[n % elements.length]);
    else if (what === "set and click" && setters.length) {
      setters[n % setters.length][1](k);
      browser.runMicrotasks();
      browser.shown("after a state was set");
      browser.click(elements[n % elements.length]);
    }
    else if (what === "set" && setters.length) {
      if (isEvent) browser.window.event = { type: "click" };
      setters[n % setters.length][1](k);
      if (n % 2) setters[(n + k) % setters.length][1](k + 1);
      browser.window.event = undefined;
      browser.shown("after a state was set");
      browser.settle();
    }
    look();
  }
  return out;
}

// All that is a bit smaller than a case.
function* smaller({ trees, steps, throws }) {
  const without = (all, i) => all.filter((_, j) => j !== i), instead = (all, i, x) => all.map((y, j) => j === i ? x : y);
  const trees_ = function* (t) {
    if (Array.isArray(t)) for (let i = 0; i < t.length; i++) {
      yield without(t, i);
      for (const u of trees_(t[i])) if (!u || !u.key || !t.some((other, j) => j !== i && other && other.key === u.key)) yield instead(t, i, u);
    } else if (t && typeof t === "object") {
      yield null;
      for (const part of ["inner", "other"]) if (t[part] !== undefined) for (const u of trees_(t[part])) if (t.type !== "many" || Array.isArray(u)) yield { ...t, [part]: u };
      if (!["many", "thrower"].includes(t.type)) yield t.inner ?? null;
    } else if (t !== null) yield null;
  };
  for (let i = 0; i < steps.length; i++) yield { trees, steps: without(steps, i), throws };
  for (let i = 0; i < trees.length; i++) for (const t of trees_(trees[i])) if (Array.isArray(t)) yield { trees: instead(trees, i, t), steps, throws };
}

// The page as a function that gives its browser. `SHOWN` is for the app.
const script = (page) => page.replace("(function (window", `browser.report = REPORT;
  var SHOWN = browser.shown = function (when) { browser.later(function () { LOG(when + ": " + browser.root.textContent); }); };
  (function (window`).replace(/browser\.start\(\);\n$/, "browser.start();\nreturn browser;");

const compare = (scripts) => (c) => {
  const [a, b] = scripts.map((s) => play(s, c));
  return a.findIndex((x, i) => x.join() !== b[i].join());
};

// Each of these is in direct/index.js, with what it would be by mistake.
const mistakes = {
  "an item isn't moved": ["if (inner.at < last) inner.isPlaced = false;", "if (inner.at < last) {}"],
  "an item isn't found by its key": ["inner.key ?? inner.at, inner]", "inner.at, inner]"],
  "a fragment alone is a list": ["value.type === Fragment && value.key === null", "false"],
  "the text of an element is a child": ["if (isText !== place.isText)", "if (false)"],
  "a value isn't written": ["if (!Object.is(value, before)) use(value, before);", "if (!Object.is(value, before) && !(old && name === 'title')) use(value, before);"],
  "a listener is an old one": ["if (!Object.is(value, before)) use(value, before);", "if (!Object.is(value, before) && !(old && name === 'onClick')) use(value, before);"],
  "a context tells nobody": ["place.places.forEach((inner) => tell(inner, context));", "{}"],
  "a state set by an event waits": ["isUrgent ?? urgent.test(window.event?.type)", "isUrgent ?? false"],
  "a state set by no event doesn't wait": ["isUrgent ?? urgent.test(window.event?.type)", "isUrgent ?? true"],
  "effects run before the page is shown": ["beginning.push(() => of(2).forEach(begin));", "layoutEffects.push(() => of(2).forEach(begin));"],
  "an effect begins before the last one ends": ["...ends(0), () => of(0).forEach(begin)", "() => of(0).forEach(begin), ...ends(0)"],
  "an effect has the values of a run that was done again": ["due = [];\n", "due ||= [];\n"],
  "an error takes nothing away": ["root.next = null;\n", "\n"],
  "a ref keeps its node": ["isFunction ? ref(null) : ref.current = null", "isFunction ? null : ref.current = null"],
  "a stopped event goes on": ["if (!event.cancelBubble) {", "{"],
};

async function tryMistakes(written, real_) {
  const file = path.join(__dirname, "../../direct/index.js"), source = fs.readFileSync(file, "utf8");
  let missed = 0;
  for (const [what, [right, wrong]] of Object.entries(mistakes)) {
    if (!source.includes(right)) throw new Error(`${right} isn't in direct/index.js`);
    const differs = compare([real_, script((await direct(written, source.replaceAll(right, wrong))).page)]);
    let seed = 0;
    while (seed < 1000 && differs(make(seed)) < 0) seed++;
    if (seed === 1000) missed++;
    console.log(`${what}: ${seed === 1000 ? "not found" : "found by app " + seed}`);
  }
  process.exitCode = missed ? 1 : 0;
}

async function main() {
  const written = withoutJsx(fs.readFileSync(path.join(__dirname, "random.jsx"), "utf8")), real_ = script(await real(compiledHere(written)));
  if (process.argv[2] === "wrong") return tryMistakes(written, real_);
  const [first = 0, count = 1000] = process.argv.slice(2).map(Number), scripts = [real_, script((await direct(written)).page)], differs = compare(scripts);
  let wrong = 0;
  for (let seed = first; seed < first + count; seed++) {
    let c = make(seed);
    if (differs(c) < 0) continue;
    if (wrong++ >= 3) continue;
    for (let next = c; next;) {
      c = next;
      next = undefined;
      for (const d of smaller(c)) if (differs(d) >= 0) { next = d; break; }
    }
    const i = differs(c), [a, b] = scripts.map((s) => play(s, c));
    console.log(`${seed}: ${JSON.stringify(c)}\n  with React, step ${i}:\n    ${a[i].join("\n    ")}\n  without:\n    ${b[i].join("\n    ")}`);
  }
  console.log(`${count} apps, ${wrong} do something else without React`);
  process.exitCode = wrong ? 1 : 0;
}

main();
