// A page in Chromium: loads a file, runs scripts in it, and gives it keys and the mouse as a user would. `CHROMIUM` is the path of the program.
const { spawn } = require("child_process"), fs = require("fs"), os = require("os"), path = require("path");

const codes = { Enter: 13, Backspace: 8, Tab: 9, ArrowDown: 40, ArrowUp: 38, " ": 32 };

module.exports = async function open(file) {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "react-compiler-chromium-"));
  const options = ["--headless", "--no-sandbox", "--disable-gpu", "--remote-debugging-port=0", "--user-data-dir=" + folder, "about:blank"];
  const child = spawn(process.env.CHROMIUM || "chromium", options, { stdio: ["ignore", "ignore", "pipe"] });
  const address = await new Promise((done, fail) => {
    let said = "";
    child.stderr.on("data", (text) => {
      said += text;
      const found = /ws:\/\/\S+/.exec(said);
      if (found) done(found[0]);
    });
    child.on("error", fail);
    child.on("exit", () => fail(new Error(said)));
  });
  const socket = new WebSocket(address), waiting = new Map(), loads = [];
  await new Promise((done) => { socket.onopen = done; });
  socket.onmessage = ({ data }) => {
    const { id, method, result, error } = JSON.parse(data), one = waiting.get(id);
    waiting.delete(id);
    if (method === "Page.loadEventFired") loads.forEach((done) => done());
    if (one) error ? one.fail(new Error(error.message)) : one.done(result);
  };
  let count = 0;
  const send = (method, params = {}, sessionId) => new Promise((done, fail) => {
    waiting.set(++count, { done, fail });
    socket.send(JSON.stringify({ id: count, method, params, sessionId }));
  });
  const { targetId } = await send("Target.createTarget", { url: "about:blank" }), { sessionId } = await send("Target.attachToTarget", { targetId, flatten: true });
  const call = (method, params) => send(method, params, sessionId);
  await call("Page.enable");
  // So tall that nothing has to be scrolled: after that Chromium moves the mouse by itself, some time later.
  await call("Emulation.setDeviceMetricsOverride", { width: 1200, height: 4000, deviceScaleFactor: 1, mobile: false });
  const isLoaded = new Promise((done) => loads.push(done));
  await call("Page.navigate", { url: "file://" + path.resolve(file) });
  await isLoaded;
  return {
    call,
    async run(script) {
      const { result, exceptionDetails } = await call("Runtime.evaluate", { expression: script, returnByValue: true, awaitPromise: true });
      if (exceptionDetails) throw new Error(exceptionDetails.exception?.description || exceptionDetails.text);
      return result.value;
    },
    async press(key) {
      const typed = { Enter: "\r", " ": " " }[key] ?? (key.length === 1 ? key : undefined);
      const event = { key, code: codes[key] ? key : undefined, windowsVirtualKeyCode: codes[key] ?? key.toUpperCase().charCodeAt(0) };
      await call("Input.dispatchKeyEvent", { type: typed ? "keyDown" : "rawKeyDown", ...event, text: typed });
      await call("Input.dispatchKeyEvent", { type: "keyUp", ...event });
    },
    async close() {
      const isOver = new Promise((done) => child.on("exit", done));
      await send("Browser.close");
      await isOver;
      fs.rmSync(folder, { recursive: true, force: true, maxRetries: 20, retryDelay: 100 });
    },
  };
};
