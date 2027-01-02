// Whole pages with the real React DOM in them, and whether `react-compiler-page --direct` takes React out (spec 003 FR1). It asks the check whether both pages show the same, however often somebody
// clicks, and that takes minutes for each page. Each app comes as the bundler writes it, and minified.
//
//   lake build react-compiler-page && cd tests/page && npm install && node whole.js [<app>...]
const { spawn } = require("child_process"), fs = require("fs"), os = require("os"), path = require("path"), { withoutJsx, real } = require("./build.js");

// `text` shows the text of its component, so the check says no. `later` needs React.
const apps = { tea: "React is gone", hooks: "React is gone", first: "React is gone", zero: "React is gone", caught: "React is gone", pushes: "React is gone", text: "React stays", later: "React stays" };
const compiler = path.join(__dirname, "../../.lake/build/bin/react-compiler-page");

async function main(names) {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "react-compiler-whole-"));
  let wrong = 0;
  await Promise.all((names.length ? names : Object.keys(apps)).flatMap((name) => [false, true].map(async (isMinified) => {
    const input = path.join(folder, `${name}${isMinified ? ".min" : ""}.js`), output = input.replace(/js$/, "out.js"), started = Date.now();
    fs.writeFileSync(input, await real(withoutJsx(fs.readFileSync(path.join(__dirname, name + ".jsx"), "utf8")), isMinified));
    const child = spawn(compiler, ["--direct", "--most", "4", input, "-o", output], { stdio: ["ignore", "ignore", "pipe"] });
    let said = "";
    child.stderr.on("data", (text) => { said += text; });
    await new Promise((done) => child.on("close", done));
    const isRight = said.split("\n").includes(apps[name]), size = (file) => (fs.statSync(file).size / 1000).toFixed(1) + " KB";
    if (!isRight) wrong++;
    console.log(`${isRight ? "" : "WRONG: "}${name}${isMinified ? ", minified" : ""}: ${apps[name]}, ${size(input)} to ${size(output)}, ${((Date.now() - started) / 60000).toFixed(1)} minutes`);
    if (!isRight) console.log(said);
  })));
  fs.rmSync(folder, { recursive: true });
  console.log(wrong ? `${wrong} are wrong` : "all as they should be");
  process.exitCode = wrong ? 1 : 0;
}

main(process.argv.slice(2));
