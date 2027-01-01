// Two scripts that show the same app, with React DOM and without React, each in a page of its own in Chromium. Both get the same steps, and after each of them what `look` sees is compared.
const fs = require("fs"), os = require("os"), path = require("path"), open = require("./chromium.js");

// What a page has before its script. `LOG` is for what happens there. Both pages have the same time of day and the same random numbers.
const prelude = `
  {
    let n = 1;
    Date.now = () => 1e12;
    Math.random = () => (n = n * 48271 % 2147483647) / 2147483647;
  }
  var logs = [], LOG = (x) => { logs.push(String(x)); }, $ = (selector) => document.querySelector(selector), click = (selector) => $(selector).click();
  var type = (selector, value) => {
    const node = $(selector);
    Object.getOwnPropertyDescriptor(Object.getPrototypeOf(node), "value").set.call(node, value);
    node.dispatchEvent(new Event("input", { bubbles: true }));
  };
  var press = (selector, key) => $(selector).dispatchEvent(new KeyboardEvent("keydown", { key, bubbles: true, cancelable: true }));
  addEventListener("error", (event) => LOG("error " + event.message));
  console.error = (x) => LOG("console " + (x?.message || x));
  // Waits this long, and then until the page has been the same for as long. There are some frames in each such time: WebKit gives a new window none for a while.
  var quiet = async (ms) => {
    const frame = () => new Promise((done) => requestAnimationFrame(done));
    for (let last, now; last !== now || last === undefined;) {
      last = now;
      await new Promise((done) => setTimeout(done, ms));
      for (let i = 0; i < 3; i++) await frame();
      now = document.documentElement.outerHTML + logs.length;
    }
  };`;

const inHtml = (text) => text.replaceAll("</script", "<\\/script").replaceAll("<!--", "<\\!--");

// A step is a function of the page, or JavaScript in it. This gives the first difference, when there is one, how many lines were logged, and how many different states there were.
module.exports = async function beside(scripts, steps, look, pause = 20) {
  const pages = [], files = [], states = new Set();
  let lines = 0, difference;
  for (const script of scripts) {
    const file = path.join(os.tmpdir(), `react-compiler-page-${process.pid}-${files.length}.html`);
    files.push(file);
    fs.writeFileSync(file, `<!doctype html><html><head><meta charset="utf-8"></head><body><div id="root"></div><script>${prelude}</script><script>${inHtml(script)}</script></body></html>`);
    pages.push(await open(file));
  }
  for (let i = 0; i <= steps.length && !difference; i++) {
    const seen = [], step = steps[i - 1];
    for (const page of pages) {
      if (typeof step === "string") await page.run(`try { ${step} } catch (error) { LOG("threw " + error.message); } undefined`);
      else if (step) await step(page);
      await page.run(`quiet(${pause})`);
      const now = await page.run(`(${look})()`);
      now["the log"] = (await page.run("logs.splice(0)")).join("\n");
      seen.push(now);
    }
    const [there, here] = seen, what = Object.keys(there).find((what) => there[what] !== here[what]);
    states.add(JSON.stringify(there));
    if (there["the log"]) lines += there["the log"].split("\n").length;
    if (what) {
      let at = 0;
      while (there[what][at] === here[what][at]) at++;
      const around = (text) => JSON.stringify(text.slice(Math.max(0, at - 120), at + 200));
      difference = `step ${i}${typeof step === "string" ? `, ${step}` : ""}, ${what}:\n  with React ${around(there[what])}\n  without    ${around(here[what])}`;
    }
  }
  for (const page of pages) await page.close();
  files.forEach((file) => fs.rmSync(file));
  return { difference, lines, states: states.size };
};

// A page that plays both scripts by itself, for a browser that nobody drives: first the one with React, and then it loads itself once more. At the end its title is `done`, and it says whether both
// were the same after each step. Of what it has seen with React it keeps only a number for each 100 letters, since there can be a lot.
module.exports.page = (scripts, steps, look, pause = 20) => `<!doctype html><html><head><meta charset="utf-8"></head><body><div id="root"></div><script>${prelude}</script><script>
  (async () => {
    const scripts = ${inHtml(JSON.stringify(scripts))}, steps = ${inHtml(JSON.stringify(steps))}, before = sessionStorage.before && JSON.parse(sessionStorage.before), seen = [], run = (0, eval);
    const numbers = (text) => (text.match(/[^]{1,100}/g) || []).map((part) => [...part].reduce((n, c) => n * 31 + c.charCodeAt() | 0, 0));
    let said;
    sessionStorage.clear();
    run(scripts[before ? 1 : 0]);
    for (let i = 0; i <= steps.length && !said; i++) {
      if (i) try { run(steps[i - 1]); } catch (error) { LOG("threw " + error.message); }
      await quiet(${pause});
      const now = (${look})();
      now["the log"] = logs.splice(0).join("\\n");
      seen.push(Object.fromEntries(Object.entries(now).map(([what, text]) => [what, numbers(text)])));
      for (const what in now) if (before && !said) {
        const [there, here] = [before[i][what], seen[i][what]], at = here.findIndex((n, k) => n !== there[k]);
        if (at >= 0 || there.length !== here.length) said = "different at step " + i + (i ? ", " + steps[i - 1] : "") + ", " + what + ". Without React there is: " + now[what].slice(at * 100, at * 100 + 300);
      }
    }
    if (!before) {
      sessionStorage.before = JSON.stringify(seen);
      return location.reload();
    }
    document.body.textContent = said || "the same after " + steps.length + " steps, " + new Set(before.map((state) => JSON.stringify(state))).size + " states";
    document.title = "done";
  })();
</script></body></html>`;

// Puts mistakes into direct/index.js, one at a time, and says whether each of them is found. `compare` gets the text of the file with the mistake.
module.exports.tryMistakes = async function (mistakes, compare) {
  const runtime = fs.readFileSync(path.join(__dirname, "../../direct/index.js"), "utf8");
  for (const [name, [right, wrong]] of Object.entries(mistakes)) {
    if (!runtime.includes(right)) throw new Error(`${right} isn't in direct/index.js`);
    const { difference } = await compare(runtime.replace(right, () => wrong));
    console.log(`${name}: ${difference ? "found, " + difference.split("\n")[0].replace(/:$/, "") : "not found"}`);
    if (!difference) process.exitCode = 1;
  }
};
