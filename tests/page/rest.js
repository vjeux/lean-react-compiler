// The app in rest.jsx with React DOM and without React (spec 003 FR10), in Chromium: what libraries use of React beside components and hooks.
//
//   lake build react-compiler && cd tests/page && npm install && CHROMIUM=/usr/bin/chromium node rest.js
//
// `node rest.js wrong` puts mistakes into direct/index.js, one at a time, and says whether each of them is found.
const fs = require("fs"), path = require("path"), { withoutJsx, scripts } = require("./build.js"), beside = require("./beside.js");

const set = (name, ...values) => values.map((x) => `SET[${JSON.stringify(name)}](${JSON.stringify(x)})`);
const state = (name, ...values) => values.map((x) => `SET.${name}.setState(${x})`);

const steps = [
  ...set("show", 1, 2), ...state("old", "{ n: 1 }, () => LOG('is set')", "(state) => ({ n: state.n + 1 })", "{ n: 3 }", "null"), "SET.old.forceUpdate()", ...state("old", "{ n: 4 }", "{ x: 1 }); SET.old.setState({ n: 6 }"),
  ...state("new", "{ n: 0 }", "{ n: 1 }"), "SET.new.forceUpdate()", ...set("theme", "t1"), ...set("show", 3),
  ...["render", "layout", "effect", "ref", "end"].flatMap((where) => set("bad " + where, 1)), ...set("bad end", 2), ...set("show", 4, 5), ...set("bad render", 1), "SET['in render'].setState({ error: null })",
  ...set("nested", "again"), ...set("bad render", 1), ...set("nested", null), ...set("bad ref", 1),
  ...set("kinds", 1, 2, 3, 4), ...set("values", 1, 2), ...set("refs", 1, 2, 3, 4), ...set("store", 1, 4, 7, 7), "SET.flush()", "SET.flush()",
  ...Array(3).fill("click('#in-portal')"), ...set("portals", 0), "click('#in-portal')", ...set("portals", 4), ...set("theme", "t2"), ...set("show", 6), ...set("head", 1, 2, 3, 4),
  "$('#keys').focus()", ...["a", "Enter", "Backspace", " ", "ArrowUp"].map((key) => (page) => page.press(key)),
  // other browsers send this event also for keys that write nothing, and 10 for Enter with Control
  ...["charCode: 10", "charCode: 5", "keyCode: 13", "keyCode: 8"].map((code) => `$('#keys').dispatchEvent(new KeyboardEvent('keypress', { ${code}, bubbles: true }))`),
];

function look() {
  const { title, head, body, activeElement } = document, scripts = new Set(body.querySelectorAll("body > script"));
  return {
    "the head": title + "\n" + head.innerHTML,
    "the page": [...body.childNodes].filter((node) => !scripts.has(node)).map((node) => node.outerHTML ?? node.nodeValue).join("\n"),
    "the focus": activeElement.id,
  };
}

// Each of these is in direct/index.js, with what it would be by mistake.
const mistakes = {
  "the older methods of a class don't run": ["if (!derive && !has(\"getSnapshotBeforeUpdate\"))", "if (false)"],
  "what `setState` gets to do is forgotten": ["if (then) done.push(then);", ""],
  "`defaultProps` are forgotten": ["others = kind.defaultProps;", "others = undefined;"],
  "two ids are the same": ["(ids++)", "(ids)"],
  "a comparison of its own isn't asked": ["isSame: isSame ?? isShallowSame", "isSame: isShallowSame"],
  "an attribute has its name from the page": ["props[reactNames[name] || name]", "props[name]"],
  "a copy of an element shows what the element did": ["Object.defineProperties(made(type, props, key), { template: { value: template }, values: { value: values } })", "Object.assign(made(type, props, key), { template, values })"],
  "a title stays where it is": ["if (isFirst && /^(title|meta|link)$/", "if (false && /^(title|meta|link)$/"],
  "a title goes away without its element": ["if (isAway) node.remove();", "if (isAway) {}"],
  "a script runs": ["if (node.nodeName !== \"SCRIPT\") return node;", "return node;"],
  "a key that writes nothing is pressed": ["return (code >= 32 || code === 13) && {", "return {"],
  "`flushSync` waits": ["    isUrgent = last;\n    flush();", "    isUrgent = last;"],
  "a root tells nobody of its errors": ["root.onUncaughtError ? root.onUncaughtError(error, { componentStack: \"\" }) : reportError(error)", "reportError(error)"],
  "an error that is gone the second time is one": ["if (!last && !thrown.length) recovered = first;", ""],
  "a store isn't asked again": ["    store.check();\n  }, [value, getSnapshot, subscribe]);", "  }, [value, getSnapshot, subscribe]);"],
  "`createElement` takes what is for React": ["const { key, __self, __source, ...given } = config ?? {}, props", "const { key, ...given } = config ?? {}, props"],
};

const both = async (runtime) => (await scripts(withoutJsx(fs.readFileSync(path.join(__dirname, "rest.jsx"), "utf8")), runtime)).map((script) => "var SET = {};\n" + script);

module.exports = { both, steps, look };

async function main(what) {
  const compare = async (runtime) => beside(await both(runtime), steps, look);
  if (what === "wrong") return beside.tryMistakes(mistakes, compare);
  const { difference, lines, states } = await compare();
  if (difference) console.log(difference);
  console.log(`${steps.length} steps, ${states} states, ${lines} lines in the log: ${difference ? "different" : "the same"}`);
  process.exitCode = difference ? 1 : 0;
}

if (require.main === module) main(process.argv[2]);
