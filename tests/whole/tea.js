// 6 of 6
// A small React: components with state and a cache, and a tree that is shown as text in the button.
var React = (function () {
  var instances = {}, instance, index, isScheduled = false, handlers = [], empty = Symbol.for("react.memo_cache_sentinel");
  function hook(make) {
    var i = index++;
    if (i === instance.length) instance.push(make());
    return [instance[i], i, instance];
  }
  function useState(initial) {
    var pair = hook(function () { return initial; });
    return [pair[0], function (next) {
      if (Object.is(pair[2][pair[1]], next)) return;
      pair[2][pair[1]] = next;
      isScheduled = true;
    }];
  }
  function c(size) {
    return hook(function () { var cells = []; for (var i = 0; i < size; i++) cells.push(empty); return cells; })[0];
  }
  function jsx(type, props, key) { return { type: type, props: props, key: key }; }
  function toText(node, path) {
    if (node === null || node === undefined || typeof node === "boolean") return "";
    if (Array.isArray(node)) return node.map(function (child, i) { return toText(child, path + "." + i); }).join("");
    if (typeof node !== "object") return String(node);
    if (typeof node.type === "function") {
      var name = path + "/" + node.type.name;
      instance = instances[name] || (instances[name] = []);
      index = 0;
      return toText(node.type(node.props), name);
    }
    if (node.props.onClick) handlers.push(node.props.onClick);
    var text = toText(node.props.children, path);
    return node.type === "strong" ? "*" + text + "*" : node.type === "li" ? "- " + text + " " : text;
  }
  function render(element) {
    var button = document.getElementById("button");
    function update() { isScheduled = false; handlers = []; button.textContent = toText(element, "root"); }
    button.addEventListener("click", function () {
      handlers.forEach(function (handler) { handler(); });
      if (isScheduled) update();
    });
    update();
  }
  return { useState: useState, c: c, jsx: jsx, jsxs: jsx, render: render };
})();
(() => {
  // app:react
  var { useState } = React;

  // app:react/jsx-runtime
  var { jsx, jsxs } = React;

  // app:app
  function StepList({
    steps: steps2,
    current
  }) {
    const items = steps2.filter((step) => step.isNeeded !== false);
    return /* @__PURE__ */ jsx("ul", {
      children: items.map((step, i) => /* @__PURE__ */ jsxs("li", {
        children: [i === current ? /* @__PURE__ */ jsx("strong", {
          children: step.name
        }) : step.name, i < current && " (done)"]
      }, step.name))
    });
  }
  function TeaTimer({
    title,
    steps: steps2
  }) {
    const [step, setStep] = useState(0);
    const last = steps2.length - 2;
    return /* @__PURE__ */ jsxs("div", {
      onClick: () => setStep(step === last ? 0 : step + 1),
      children: [/* @__PURE__ */ jsxs("h1", {
        children: [title, ": "]
      }), /* @__PURE__ */ jsx(StepList, {
        steps: steps2,
        current: step
      })]
    });
  }
  var steps = [{
    name: "Boil the water"
  }, {
    name: "Add sugar",
    isNeeded: false
  }, {
    name: "Steep the tea"
  }, {
    name: "Enjoy"
  }];
  var app_default = /* @__PURE__ */ jsx(TeaTimer, {
    title: "Tea",
    steps
  });

  // <stdin>
  React.render(app_default);
})();
