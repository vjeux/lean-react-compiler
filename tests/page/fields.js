// The app in fields.jsx with React DOM and without React (spec 003), each in a page of its own in Chromium. Both get the same keys and clicks, as from a user, and after each of them the document,
// the state of all fields, the focus, the selection and what the listeners said are compared.
//
//   lake build react-compiler && cd tests/page && npm install && CHROMIUM=/usr/bin/chromium node fields.js
//
// `node fields.js wrong` puts mistakes into direct/index.js, one at a time, and says whether each of them is found.
const fs = require("fs"), path = require("path"), { withoutJsx, scripts } = require("./build.js"), beside = require("./beside.js");

/* ---- What a user does ---- */

const press = (key) => (page) => page.press(key);
const type = (keys) => [...keys].map(press);

const mouse = (id, types) => async (page) => {
  const { x, y } = await page.run(`(() => {
    const { left, top, width, height } = document.getElementById(${JSON.stringify(id)}).getBoundingClientRect();
    return { x: left + Math.min(3, width / 2), y: top + Math.min(3, height / 2) };
  })()`);
  for (const type of types) await page.call("Input.dispatchMouseEvent", { type, x, y, ...type === "mouseMoved" ? {} : { button: "left", clickCount: 1 } });
};
const move = (id) => mouse(id, ["mouseMoved"]), click = (id) => mouse(id, ["mouseMoved", "mousePressed", "mouseReleased"]);

const on = (id, script) => (page) => page.run(`{ const node = document.getElementById(${JSON.stringify(id)}); ${script} }`);
const focus = (id) => on(id, "node.focus();"), caret = (id, at) => on(id, `node.focus(); node.setSelectionRange(${at}, ${at});`);
// The menu of a <select> isn't a part of the page.
const choose = (id, script) => on(id, `${script}; for (const type of ["input", "change"]) node.dispatchEvent(new Event(type, { bubbles: true }));`);
const times = (n, step) => Array.from({ length: n }, () => step);

const steps = [
  ...type("hi"), press("Enter"), press("x"), press("Tab"),
  focus("plain"), ...type("abc"), caret("plain", 1), press("X"), press("Backspace"), focus("upper"), ...type("ab"), caret("upper", 1), ...type("cd"),
  focus("limited"), ...type("cdefg"), caret("limited", 0), press("Q"), focus("fixed"), press("z"), caret("fixed", 1), press("z"),
  focus("count"), press("Backspace"), ...type("05.50"), press("ArrowUp"), ...times(4, press("Backspace")), ...type("-3"),
  click("check"), click("check"), click("stuck"), click("free"), click("radio-b"), click("radio-c"), click("radio-a"), click("radio-a"), focus("radio-b"), press("ArrowDown"), press("ArrowUp"), press(" "),
  choose("one", "node.value = 'a'"), choose("one", "node.value = 'c'"), choose("many", "node.options[1].selected = true; node.options[0].selected = false"), choose("free-one", "node.value = '1'"),
  click("multiple"), choose("free-one", "node.options[0].selected = node.options[1].selected = true"), click("multiple"), click("multiple"),
  caret("area", 3), ...type("z1z"), press("Enter"), press("q"), focus("free-area"), press("w"),
  focus("first"), press("Enter"), focus("first"), press("Enter"), focus("first"), press("Enter"), click("second"),
  move("inner"), move("middle"), move("outer"), move("styles"), move("middle"), move("computed"),
  ...times(9, click("styles")), ...times(7, click("link")), ...times(7, click("html")), ...times(7, click("swap")), ...times(3, click("svg")),
  focus("in-form"), press("e"), click("send"), press("Enter"), focus("in-form"), press("Enter"), click("send"), click("clear"), on("form", "node.reset();"),
  caret("move-x", 2), press("ArrowUp"), press("7"), press("ArrowUp"), press("8"), caret("move-z", 1), press("ArrowUp"),
  click("retype"), click("retype"), choose("typed", "node.value = 7"), click("retype"),
  click("summary"), click("video"), click("summary"), click("video"), click("summary"), ...times(9, click("spread")), ...times(5, click("computed")),
];

/* ---- What one can see ---- */

function look() {
  const fields = ["value", "defaultValue", "checked", "defaultChecked", "type", "name", "selected", "defaultSelected", "disabled", "multiple", "muted", "open"];
  const nodes = [...document.querySelectorAll("input, textarea, select, option, button, video, details")], { activeElement: active } = document;
  return {
    "the document": document.getElementById("root").innerHTML,
    "the fields": nodes.map((node) => `${node.id || node.value}: ${fields.filter((name) => name in node).map((name) => `${name} ${node[name]}`).join(", ")}`).join("\n"),
    "the focus": `${active.id} ${/^(text|password|textarea)$/.test(active.type) ? active.selectionStart + " to " + active.selectionEnd : ""}`,
    "elements that aren't HTML": [...document.querySelectorAll("svg, svg *")].map((node) => node.namespaceURI + " " + node.tagName).join("\n"),
  };
}

/* ---- The comparison ---- */

// Each of these is in direct/index.js, with what it would be by mistake.
const mistakes = {
  "a field keeps what the user wrote": ["    all.forEach(restore);", ""],
  "what moves loses the focus": ["more.focus = keepFocus;", ""],
  "a radio button forgets the others": ["for (const other of all) if (other !== node) other.restore_?.();", ""],
  "no number has pixels": ["!isIn(unitless, name) ? value + \"px\"", "false ? value + \"px\""],
  "what is inside is entered first": ["left.includes(node)).reverse()", "left.includes(node))"],
  "what is in an <svg> is HTML": ["isInside ? around.namespaceURI : spaces[tag]", "spaces[tag]"],
  "the number 5. is 5": ["type === \"number\" ? ", "false ? "],
  "a listener of a moved field hears of it": ["  isQuiet = true;", ""],
  "a link can run code": ["isUrl ? safe(value) : value", "value"],
  "the focus isn't given": ["node.focus(); };", "{} };"],
};

async function main(what) {
  const written = withoutJsx(fs.readFileSync(path.join(__dirname, "fields.jsx"), "utf8")), compare = async (runtime) => beside(await scripts(written, runtime), steps, look);
  if (what === "wrong") return beside.tryMistakes(mistakes, compare);
  const { difference, lines } = await compare();
  if (difference) console.log(difference);
  console.log(`${steps.length} steps, in which the listeners say ${lines} lines: ${difference ? "different" : "the same"}`);
  process.exitCode = difference ? 1 : 0;
}

main(process.argv[2]);
