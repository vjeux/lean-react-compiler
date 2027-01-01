// 0 of 3
// A page that asks a server for its names. What comes back isn't known, so the check can't follow it, and the page stays as it is.
var React = (function () {
  var cells = [], index, isScheduled = false, view;
  function useState(initial) {
    var i = index++;
    if (i === cells.length) cells.push(typeof initial === "function" ? initial() : initial);
    return [cells[i], function (next) { cells[i] = next; if (!isScheduled) { isScheduled = true; render(view); } }];
  }
  function render(app) {
    view = app;
    isScheduled = false;
    index = 0;
    document.getElementById("button").textContent = app({}).props.children;
  }
  return { useState: useState, jsx: function (type, props) { return { type: type, props: props }; }, render: render };
})();
(() => {
  var { useState, jsx } = React;
  function App() {
    const [names, setNames] = useState([]);
    if (names.length === 0) fetch("/names").then((answer) => answer.json()).then(setNames);
    const text = names.map((name) => name.trim()).join(", ");
    return jsx("p", { children: text });
  }
  React.render(App);
})();
