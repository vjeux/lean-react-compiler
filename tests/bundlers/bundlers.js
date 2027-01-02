// Whole pages with React DOM in them, as four bundlers write them, and what `react-compiler --direct` makes of each (spec 003 FR10), in Chromium. Each bundler has its own way to put the modules of
// React into one script, and a minifier leaves little of it. After each step both pages have to show the same.
//
//   lake build react-compiler && (cd tests/page && npm install) && (cd tests/libraries && npm install) && cd tests/bundlers && npm install && CHROMIUM=/usr/bin/chromium node bundlers.js [<library>...]
//
// It takes the app of ../page/tea.jsx and two of ../libraries, or those that are named.
const fs = require("fs"), os = require("os"), path = require("path"), { withoutJsx, compiledHere } = require("../page/build.js"), beside = require("../page/beside.js"), { look } = require("../libraries/libraries.js");
const esbuild = require("../page/node_modules/esbuild"), list = require("../libraries/list.js");

const folders = ["../libraries/node_modules", "../page/node_modules"].map((folder) => path.join(__dirname, folder)), production = { "process.env.NODE_ENV": '"production"' };

const webpack = (options) => async (input, output, minimize) => {
  const config = {
    mode: "production", entry: input, resolve: { modules: folders }, output: { path: path.dirname(output), filename: path.basename(output) }, optimization: { minimize, ...options }, devtool: false,
    performance: { hints: false },
  };
  await new Promise((done, fail) => require("webpack")(config, (error, stats) => error || stats.hasErrors() ? fail(error || new Error(stats.toString())) : done()));
};

const bundlers = {
  esbuild: (input, output, minify) => esbuild.build({ entryPoints: [input], nodePaths: folders, bundle: true, minify, format: "iife", outfile: output, define: production }),
  async rolldown(input, output, minify) {
    const { rolldown } = await import("rolldown");
    await (await rolldown({ input, resolve: { modules: folders }, transform: { define: production }, logLevel: "silent" })).write({ file: output, format: "iife", minify });
  },
  async rollup(input, output, minify) {
    const { rollup } = await import("rollup"), [commonjs, resolve, replace] = await Promise.all(["commonjs", "node-resolve", "replace"].map(async (name) => (await import("@rollup/plugin-" + name)).default));
    const plugins = [replace({ ...production, preventAssignment: true }), resolve({ browser: true, modulePaths: folders }), commonjs()];
    await (await rollup({ input, plugins, onwarn() {} })).write({ file: output, format: "iife" });
    if (minify) fs.writeFileSync(output, esbuild.transformSync(fs.readFileSync(output, "utf8"), { minify }).code);
  },
  webpack: webpack({}),
  // each module in a function of its own, and these in an object
  "webpack, modules apart": webpack({ concatenateModules: false }),
};

// The same pages, each with its steps.
const clicks = Array.from({ length: 12 }, (_, i) => `{ const all = $("#root").querySelectorAll("*"); all[${i * 7} % all.length].click(); }`);
const apps = (names) => [
  ...names.length ? [] : [{ library: "tea.jsx", app: fs.readFileSync(path.join(__dirname, "../page/tea.jsx"), "utf8"), steps: clicks }],
  ...list.filter(({ library }) => names.length ? names.includes(library) : ["react-redux", "swr"].includes(library)),
];

async function main(names) {
  // among the libraries, so that a bundler finds them
  const folder = fs.mkdtempSync(path.join(__dirname, "../libraries/page-")), out = fs.mkdtempSync(path.join(os.tmpdir(), "react-compiler-bundlers-"));
  let same = 0, count = 0;
  try {
    const entry = path.join(folder, "main.js");
    fs.writeFileSync(entry, 'import app from "./app.js"; import { createRoot } from "react-dom/client"; createRoot(document.getElementById("root")).render(app);');
    for (const { library, app, steps } of apps(names)) {
      fs.writeFileSync(path.join(folder, "app.js"), withoutJsx(app));
      for (const [name, bundle] of Object.entries(bundlers)) for (const isMinified of [false, true]) {
        const file = path.join(out, `page-${count++}.js`);
        await bundle(entry, file, isMinified);
        const page = fs.readFileSync(file, "utf8"), what = `${library} by ${name}${isMinified ? ", minified" : ""}`;
        let converted;
        try { converted = compiledHere(page, "--direct"); } catch {
          console.log(`${what}: needs React`);
          continue;
        }
        const { difference, states } = await beside([page, converted], steps, look, 40);
        if (!difference) same++;
        const size = (text) => (text.length / 1000).toFixed(0) + " KB";
        console.log(`${what}: ${difference ? "different" : "the same"} after ${steps.length} steps, ${states} states, ${size(page)} with React, ${size(converted)} without`);
        if (difference) console.log(difference);
      }
    }
  } finally {
    fs.rmSync(folder, { recursive: true });
    fs.rmSync(out, { recursive: true });
  }
  console.log(`${same} of ${count} are the same`);
  process.exit(same === count ? 0 : 1);
}

main(process.argv.slice(2));
