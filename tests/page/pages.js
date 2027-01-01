// Pages for browsers that nobody drives. Each of them plays an app with React DOM and then without React, and says whether both are the same after each step (`page` in beside.js). Its title is
// `done` then. The apps are the six of build.js, where a step is a click on some element, the one in rest.jsx, and those of ../libraries. In `pushes`, which breaks a rule of React, the first
// click shows something else.
//
//   lake build react-compiler && (cd tests/page && npm install) && (cd tests/libraries && npm install) && node tests/page/pages.js <directory>
const fs = require("fs"), path = require("path"), { withoutJsx, scripts } = require("./build.js"), { page } = require("./beside.js"), rest = require("./rest.js"), libraries = require("../libraries/libraries.js");

const look = () => ({ "the page": document.getElementById("root").innerHTML });
const clicks = Array.from({ length: 40 }, (_, i) => `{ const all = $("#root").querySelectorAll("*"); all[${i * 7} % all.length]?.click(); }`);

async function main(out) {
  fs.mkdirSync(out, { recursive: true });
  const write = (name, ...of) => {
    fs.writeFileSync(path.join(out, name + ".html"), page(...of));
    console.log(name);
  };
  for (const name of ["tea", "hooks", "first", "zero", "caught", "pushes"]) write(name, await scripts(withoutJsx(fs.readFileSync(path.join(__dirname, name + ".jsx"), "utf8"))), clicks, look);
  // keys come from somebody who drives a browser
  write("rest", await rest.both(), rest.steps.filter((step) => typeof step === "string"), rest.look);
  for (const { library, app, steps } of require("../libraries/list.js")) write(library.replace(/\W+/g, "-").replace(/^-/, ""), await libraries.both(app), steps, libraries.look, 80);
}

main(process.argv[2]);
