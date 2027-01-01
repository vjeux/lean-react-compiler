// 5 of 6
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
  function List({
    items
  }) {
    return /* @__PURE__ */ jsx("ul", {
      children: items.map((item) => /* @__PURE__ */ jsx("li", {
        children: item
      }, item))
    });
  }
  function App({
    items
  }) {
    const [count, setCount] = useState(0);
    const add = () => {
      if (count === 3) return;
      items.push("tea " + count);
      setCount(count + 1);
    };
    return /* @__PURE__ */ jsxs("div", {
      onClick: add,
      children: [/* @__PURE__ */ jsx(List, {
        items
      }), /* @__PURE__ */ jsx("p", {
        children: count
      })]
    });
  }
  var app_default = /* @__PURE__ */ jsx(App, {
    items: ["water"]
  });

  // <stdin>
  React.render(app_default);
})();
