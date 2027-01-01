// Every attribute that React DOM knows, on 17 elements, and from one kind of value to another: with React DOM and without React (spec 003), in Chromium. Each attribute is there twice: written
// out, so that the compiler gives it its name, and in `{...properties}`, so that only direct/index.js does.
//
//   lake build react-compiler && cd tests/page && npm install && CHROMIUM=/usr/bin/chromium node attributes.js [<first> <count>]
//
// `node attributes.js wrong` puts mistakes into direct/index.js, one at a time, and says whether each of them is found.
const fs = require("fs"), os = require("os"), path = require("path"), { withoutJsx, compiledHere, scripts } = require("./build.js"), open = require("./chromium.js");

const development = fs.readFileSync(require.resolve("react-dom/client").replace("client.js", "cjs/react-dom-client.development.js"), "utf8"), from = development.indexOf("possibleStandardNames = {");
const known = [...new Set([...development.slice(from, development.indexOf("};", from)).matchAll(/:\s*"([^"]+)"/g)].map(([, name]) => name))];
// `is` makes another element, and the others are no attributes. What they do is in random.js and fields.js.
const all = [...known.filter((name) => !["children", "dangerouslySetInnerHTML", "style", "is"].includes(name)),
  "data-x", "aria-label", "dataX", "foo", "fooBar", "Title", "onfoo", "onFoo", "xlinkFoo", "xmlFoo", "--x", "on", "srcset", "tabindex", "class"];
const tags = ["div", "a", "img", "input", "select", "textarea", "option", "button", "form", "video", "iframe", "svg", "td", "li", "details", "object", "label"];

const isOfForm = (name) => name === "action" || name === "formAction", isPlain = (name) => /^\w[\w-]*$/.test(name);

// An app that shows all of them with one value. With `GIVE` somebody else can change that.
const app = (names) => `import { useState } from "react";
const names = ${JSON.stringify(names)}, tags = ${JSON.stringify(tags)};
function Open({ tag: Tag, name, value }) { return <Tag {...{ [name]: value }} />; }
${names.map((name, i) => {
  // a form with a function for its action keeps React, and the compiler doesn't know what a variable is
  const one = (tag) => isOfForm(name) ? `<${tag} />` : `<${tag} ${isPlain(name) ? `${name}={value}` : `{...{ ${JSON.stringify(name)}: value }}`} />`;
  return `function A${i}({ value }) { return <section id={${JSON.stringify(name)}}>${tags.map(one).join("")}</section>; }`;
}).join("\n")}
function App() {
  const [[value], set] = useState([FIRST]);
  GIVE(set);
  return (
    <main>
      ${names.map((_, i) => `<A${i} value={value} />`).join("\n      ")}
      {names.map((name) => <section key={name} id={"open " + name}>
        {tags.map((tag) => <Open key={tag} tag={tag} name={name} value={(name === "action" || name === "formAction") && typeof value === "function" ? null : value} />)}
      </section>)}
    </main>
  );
}
export default <App />;`;

// What runs in the page: each app with one value, and then with another one.
async function compareAll(starts, tags) {
  const values = ["x", "", 0, 1, -1, 2.5, NaN, true, false, null, undefined, () => 1, Symbol("s"), { toString: () => "obj" }, "javascript:1", " 5 ", "5", 10n];
  const fields = ["value", "defaultValue", "checked", "defaultChecked", "type", "name", "selected", "defaultSelected", "multiple", "muted", "size"];
  const wait = () => new Promise((done) => { const channel = new MessageChannel(); channel.port1.onmessage = done; channel.port2.postMessage(null); });
  const toText = (value) => {
    switch (typeof value) {
      case "string": return JSON.stringify(value);
      case "bigint": return value + "n";
      case "function": return "a function";
      default: return value && typeof value === "object" ? "an object" : String(value);
    }
  };
  const look = (root) => Object.fromEntries([...root.querySelectorAll("section")].map((part) => [part.id, [...part.children].map((node) =>
    node.outerHTML + fields.filter((name) => name in node).map((name) => `\n      ${name} ${typeof node[name]} ${node[name]}`).join(""))]));
  const differences = new Map(), errors = [];
  addEventListener("error", (event) => { errors.push(event.message); event.preventDefault(); });
  let count = 0;
  for (let i = 0; i < values.length; i++) for (const j of [(i + 1) % values.length, (i * 5 + 3) % values.length, (i * 7 + 9) % values.length]) {
    const seen = [];
    for (const start of starts) {
      const root = document.body.appendChild(document.createElement("div"));
      let set;
      start(root, values[i], (f) => { set = f; });
      for (let n = 0; n < 6; n++) await wait();
      const first = look(root);
      set([values[j]]);
      for (let n = 0; n < 6; n++) await wait();
      seen.push([first, look(root), errors.splice(0).join("; ")]);
      root.remove();
    }
    const [there, here] = seen;
    for (const step of [0, 1]) for (const name of new Set([...Object.keys(there[step]), ...Object.keys(here[step])])) tags.forEach((tag, k) => {
      const [a, b] = [there, here].map((one) => one[step][name]?.[k] ?? "nothing: " + one[2]);
      count++;
      const value = step ? `from ${toText(values[i])} to ${toText(values[j])}` : toText(values[i]);
      if (a !== b && !differences.has(name + tag)) differences.set(name + tag, `${name} of <${tag}>, ${value}\n    with React ${a}\n    without ${b}`);
    });
  }
  return { count, differences: [...differences.values()] };
}

async function compareNames(names, runtime) {
  const file = path.join(os.tmpdir(), `react-compiler-attributes-${process.pid}.html`);
  const starts = (await scripts(withoutJsx(app(names)), runtime)).map((script) => `function (root, FIRST, GIVE) { ${script.replaceAll("</script", "<\\/script")} }`);
  fs.writeFileSync(file, `<!doctype html><meta charset="utf-8"><body><script>var STARTS = [${starts.join(", ")}];</script></body>`);
  const page = await open(file), found = await page.run(`(${compareAll})(STARTS, ${JSON.stringify(tags)})`);
  await page.close();
  fs.rmSync(file);
  return found;
}

// Each of these is in direct/index.js, with what it would be by mistake, and an attribute that shows it.
const mistakes = {
  "a flag can be false": ["disabled", "set(node, name, isYes(value) ? \"\" : null);", "set(node, name, isNothing(value) ? null : value);"],
  "`null` and `undefined` are something": ["muted", " && (value != null || before != null)", ""],
  "`true` is a text": ["title", "typeof value === \"boolean\" && !/^(data|aria)-/i.test(name) ? null : value", "false ? null : value"],
  "a hyphen is missing": ["strokeWidth", "isIn(hyphens, x) ?", "false ?"],
  "an image has an empty source": ["src", "(value !== \"\" || mayBeEmpty)", "true"],
  "zero rows": ["rows", "value >= 1", "value >= 0"],

};

async function tryMistakes() {
  const source = fs.readFileSync(path.join(__dirname, "../../direct/index.js"), "utf8");
  for (const [what, [name, right, wrong]] of Object.entries(mistakes)) {
    if (!source.includes(right)) throw new Error(`${right} isn't in direct/index.js`);
    const { differences } = await compareNames([name], source.replace(right, () => wrong));
    console.log(`${what}: ${differences.length ? `found, ${differences[0].split("\n")[0]}` : "not found"}`);
    if (!differences.length) process.exitCode = 1;
  }
}

async function main(first = 0, count = all.length) {
  let compared = 0, differs = 0;
  // not too many on one page
  for (let i = first; i < Math.min(first + count, all.length); i += 10) {
    const found = await compareNames(all.slice(i, Math.min(i + 10, first + count)));
    compared += found.count;
    differs += found.differences.length;
    found.differences.forEach((text) => console.log(text));
  }
  console.log(`${compared} elements compared, ${differs} that differ`);
  process.exitCode = differs ? 1 : 0;
}

if (process.argv[2] === "wrong") tryMistakes();
else main(...process.argv.slice(2).map(Number));
