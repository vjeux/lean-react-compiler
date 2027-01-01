// The apps of list.js with React DOM and without React (spec 003 FR10), in Chromium. With React it's what a bundler makes of an app. Without React the bundler puts the app and its libraries into
// one module, with React outside, and `react-compiler --direct` converts that. After each step the document, the fields, the focus, the style sheets and what was logged are compared.
//
//   lake build react-compiler && (cd tests/page && npm install) && cd tests/libraries && npm install && CHROMIUM=/usr/bin/chromium node libraries.js [<library>...]
//
// It says for each library whether both are the same, and how many bytes the whole app has, minified.
const fs = require("fs"), path = require("path"), { withoutJsx, compiledHere } = require("../page/build.js"), beside = require("../page/beside.js");
const esbuild = require("../page/node_modules/esbuild"), list = require("./list.js"), { dependencies } = require("./package.json");

const runtime = fs.readFileSync(path.join(__dirname, "../../direct/index.js"), "utf8");

// A script or a module. `files` has the text of some modules, by their names, and React is in tests/page.
const bundle = async (code, files, options) => (await esbuild.build({
  stdin: { contents: code, resolveDir: __dirname }, nodePaths: [path.join(__dirname, "../page/node_modules")], bundle: true, write: false, define: { "process.env.NODE_ENV": '"production"' }, logLevel: "error",
  plugins: [{
    name: "files", setup(build) {
      build.onResolve({ filter: /^(app|react-compiler\/direct)$/ }, ({ path }) => ({ path, namespace: "files" }));
      build.onLoad({ filter: /.*/, namespace: "files" }, ({ path }) => ({ contents: files[path], resolveDir: __dirname }));
    },
  }],
  ...options,
})).outputFiles[0].text;

const show = (root) => `import app from "app"; import { createRoot } from "${root}"; createRoot(document.getElementById("root")).render(app);`;
const script = { format: "iife", minify: true }, reactOutside = { format: "esm", external: ["react", "react-dom"] };

function look() {
  const { activeElement: active } = document, styles = [...document.querySelectorAll("style")].flatMap(({ sheet }) => [...sheet?.cssRules || []].map(({ cssText }) => cssText));
  document.querySelectorAll("script").forEach((node) => node.remove());
  return {
    "the document": document.head.innerHTML + "\n" + document.body.innerHTML,
    "the fields": [...document.querySelectorAll("input, textarea, select")].map(({ id, value, checked }) => `${id} ${value} ${checked}`).join("\n"),
    "the focus": active?.id || active?.tagName,
    "the styles": styles.join("\n"),
  };
}

// The app as a script with React and as one without, or nothing when it needs React.
async function both(app) {
  const code = withoutJsx(app), module_ = await bundle(code, {}, reactOutside);
  let converted;
  try { converted = compiledHere(module_, "--direct"); } catch { return; }
  return [await bundle(show("react-dom/client"), { app: code }, script), await bundle(show("react-compiler/direct"), { app: converted, "react-compiler/direct": runtime }, script)];
}

module.exports = { both, look };

async function compare({ app, steps }) {
  const scripts = await both(app);
  if (!scripts) return { said: "needs React" };
  const { difference, states } = await beside(scripts, steps, look, 80);
  const [withReact, without] = scripts.map((script) => (script.length / 1000).toFixed(0) + " KB");
  return { isSame: !difference, said: `${difference ? "different" : "the same"} after ${steps.length} steps, ${states} states, ${withReact} with React, ${without} without`, difference };
}

async function main(names) {
  const all = list.filter(({ library }) => !names.length || names.includes(library));
  let same = 0;
  for (const one of all) {
    const { isSame, said, difference } = await compare(one);
    if (isSame) same++;
    console.log(`${one.library} ${dependencies[one.library]}: ${said}`);
    if (difference) console.log(difference);
  }
  console.log(`${same} of ${all.length} are the same`);
  process.exitCode = same === all.length ? 0 : 1;
}

if (require.main === module) main(process.argv.slice(2));
