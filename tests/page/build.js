// Makes pages for the check: each app in one script with all that it needs, as it is written, compiled here, and compiled by React Compiler 1.0.0.
//
//   lake build react-compiler && cd tests/page && npm install && node build.js <folder> [small|real]
//
// With `small` the app comes with the React of 50 lines in small-react.js, and with `real` with React DOM and the parts of a browser in browser.js. Both show their document as
// text in the button of the page. A file whose name begins with `same` has to show the same as the page as it is written, however often somebody clicks, and one that begins with
// `other` something else at some click. With `real` there is a page without React, too, where that is possible (`direct`, spec 003), and it says how long its script is.
// `lake exe facts-check named --page button <folder>/tea.js <folder>/tea/*.js` in lean-web-facts says whether that is so.
const { execFileSync } = require("child_process"), fs = require("fs"), os = require("os"), path = require("path");
const babel = require("@babel/core"), esbuild = require("esbuild");

// What becomes of each app, compiled here and by React Compiler.
const apps = { tea: ["same", "same"], pushes: ["other", "other"], first: ["same", "other"], zero: ["same", "other"], caught: ["same", "other"], hooks: ["same", "same"] };
const compiler = path.join(__dirname, "../../.lake/build/bin/react-compiler");

const text = (file) => fs.readFileSync(path.join(__dirname, file), "utf8");

// JSX as calls of react/jsx-runtime.
const withoutJsx = (code, ...plugins) => babel.transformSync(code, {
  babelrc: false, configFile: false, filename: "app.jsx", plugins, presets: [[require.resolve("@babel/preset-react"), { runtime: "automatic", development: false }]],
}).code;

function compiledHere(code, ...options) {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "react-compiler-")), input = path.join(folder, "in.js"), output = path.join(folder, "out.js");
  fs.writeFileSync(input, code);
  try {
    execFileSync(compiler, [input, "-o", output, ...options], { stdio: ["ignore", "inherit", "inherit"] });
    return fs.readFileSync(output, "utf8");
  } finally {
    fs.rmSync(folder, { recursive: true });
  }
}

// One script from the module of an app. `modules` says what an import gives, or nothing when it is the package of that name.
function bundle(code, entry, modules, minify = false) {
  return esbuild.build({
    stdin: { contents: entry, resolveDir: __dirname }, bundle: true, minify, write: false, format: "iife", platform: "browser", define: { "process.env.NODE_ENV": '"production"' },
    plugins: [{
      name: "app", setup(build) {
        build.onResolve({ filter: /.*/ }, ({ path: name }) => name === "app" || modules[name] ? { path: name, namespace: "app" } : undefined);
        build.onLoad({ filter: /.*/, namespace: "app" }, ({ path: name }) => ({ contents: name === "app" ? code : modules[name], resolveDir: __dirname }));
      },
    }],
  }).then((result) => result.outputFiles[0].text);
}

// The page with the small React.
async function small(code) {
  const names = { react: "useState", "react/jsx-runtime": "jsx, jsxs", "react/compiler-runtime": "c" };
  const modules = Object.fromEntries(Object.entries(names).map(([module, all]) => [module, `export const { ${all} } = React;`]));
  return text("small-react.js") + await bundle(code, 'import app from "app"; React.render(app);', modules);
}

// The page with the real one. What React DOM asks a browser for are parameters here, so only the app with its React can be minified.
async function real(code, minify = false) {
  const asked = {
    window: "browser.window", document: "browser.document", setTimeout: "browser.later", clearTimeout: "function () {}", queueMicrotask: "browser.soon",
    MessageChannel: "browser.MessageChannel", performance: "{ now: function () { return 0; } }", reportError: "browser.report", requestAnimationFrame: "browser.later",
    AbortController: "undefined", setImmediate: "undefined", __REACT_DEVTOOLS_GLOBAL_HOOK__: "undefined",
  };
  const script = await bundle(code, 'import app from "app"; import { createRoot } from "react-dom/client"; createRoot(browser.root).render(app);', {}, minify);
  return text("browser.js") + `(function (${Object.keys(asked).join(", ")}) {\n${script}})(${Object.values(asked).join(", ")});\nbrowser.start();\n`;
}

// The page with an app that needs no React (spec 003), and the same parts of a browser.
const withoutReact = (code) => text("browser.js") + `(function (window, document, root, queueMicrotask, MessageChannel, reportError) {
${code}})(browser.window, browser.document, browser.root, browser.soon, browser.MessageChannel, browser.report);\nbrowser.start();\n`;

// The same, compiled here, and how many bytes the app has then, or nothing when it needs React for something.
async function direct(written, runtime = text("../../direct/index.js")) {
  let code;
  try { code = compiledHere(written, "--direct"); } catch { return; }
  const entry = 'import app from "app"; import { createRoot } from "react-compiler/direct"; createRoot(root).render(app);';
  const modules = { "react-compiler/direct": runtime };
  return { page: withoutReact(await bundle(code, entry, modules)), bytes: (await bundle(code, entry, modules, true)).length };
}

// Two scripts that show an app in `root`, for a real browser: with React DOM, and without React.
async function scripts(written, runtime = text("../../direct/index.js")) {
  const entry = (module) => `import app from "app"; import { createRoot } from "${module}"; createRoot(root).render(app);`;
  return [await bundle(written, entry("react-dom/client"), {}), await bundle(compiledHere(written, "--direct"), entry("react-compiler/direct"), { "react-compiler/direct": runtime })];
}

module.exports = { withoutJsx, compiledHere, real, direct, scripts };

async function main(out, react = "small") {
  const page = { small, real }[react];
  for (const [name, [here, there]] of Object.entries(apps)) {
    if (react === "small" && name === "hooks") continue; // It has only useState.
    const source = text(name + ".jsx"), written = withoutJsx(source);
    const original = withoutJsx(source, [require.resolve("babel-plugin-react-compiler"), { panicThreshold: "all_errors" }]);
    fs.mkdirSync(path.join(out, name), { recursive: true });
    fs.writeFileSync(path.join(out, name + ".js"), await page(written));
    fs.writeFileSync(path.join(out, name, here + "-compiled.js"), await page(compiledHere(written)));
    fs.writeFileSync(path.join(out, name, there + "-original.js"), await page(original));
    if (react !== "real") continue;
    const byHand = path.join(__dirname, name + ".direct.js"), converted = await direct(written);
    if (fs.existsSync(byHand)) fs.writeFileSync(path.join(out, name, "same-by-hand.js"), withoutReact(fs.readFileSync(byHand, "utf8")));
    if (!converted) continue;
    fs.writeFileSync(path.join(out, name, here + "-direct.js"), converted.page);
    console.log(`${name} without React: ${converted.bytes} bytes`);
  }
}

if (require.main === module) main(...process.argv.slice(2));
