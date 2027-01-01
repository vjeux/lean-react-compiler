// The parts of a browser that React DOM 19.3.1 asks for, written in JavaScript: a document with what is in it, listeners, and tasks that run when the script is through. What the
// document looks like is shown as text in the button of the page. There is no time and no chance here: performance.now() is 0, and Math.random() has one text.
var browser = (function (page) {
  var tasks = [], microtasks = [], empty = "http://www.w3.org/1999/xhtml";
  function make(type, name) {
    var node = { nodeType: type, nodeName: name, ownerDocument: type === 9 ? null : document_, parentNode: null, children: [], listeners: [] };
    Object.setPrototypeOf(node, prototype);
    if (type === 1) { node.tagName = name; node.namespaceURI = empty; node.attributes = {}; node.style = {}; node.onclick = null; }
    if (type === 3) node.nodeValue = "";
    return node;
  }
  var prototype = {
    get firstChild() { return this.children[0] || null; },
    get lastChild() { return this.children[this.children.length - 1] || null; },
    get nextSibling() { var all = this.parentNode ? this.parentNode.children : []; return all[all.indexOf(this) + 1] || null; },
    get previousSibling() { var all = this.parentNode ? this.parentNode.children : []; return all[all.indexOf(this) - 1] || null; },
    get textContent() { return this.nodeType === 3 ? this.nodeValue : this.children.map(function (c) { return c.textContent; }).join(""); },
    set textContent(text) {
      if (this.nodeType === 3) { this.nodeValue = text; return; }
      this.children.forEach(function (c) { c.parentNode = null; });
      this.children = [];
      if (text !== "") this.appendChild(document_.createTextNode(text));
    },
    appendChild: function (child) { return this.insertBefore(child, null); },
    insertBefore: function (child, before) {
      if (child.parentNode) child.parentNode.removeChild(child);
      this.children.splice(before ? this.children.indexOf(before) : this.children.length, 0, child);
      child.parentNode = this;
      return child;
    },
    removeChild: function (child) { this.children.splice(this.children.indexOf(child), 1); child.parentNode = null; return child; },
    getRootNode: function () { var node = this; while (node.parentNode) node = node.parentNode; return node; },
    contains: function (other) { while (other && other !== this) other = other.parentNode; return !!other; },
    setAttribute: function (name, value) { this.attributes[name] = "" + value; },
    removeAttribute: function (name) { delete this.attributes[name]; },
    addEventListener: function (type, listener, options) { this.listeners.push({ type: type, listener: listener, capture: options === true || !!(options && options.capture) }); },
    removeEventListener: function (type, listener) { this.listeners = this.listeners.filter(function (l) { return l.type !== type || l.listener !== listener; }); }
  };
  var document_ = null, window_ = {};
  document_ = make(9, "#document");
  document_.createElement = function (name) { return make(1, name.toUpperCase()); };
  document_.createElementNS = function (space, name) { var node = make(1, name); node.namespaceURI = space; return node; };
  document_.createTextNode = function (text) { var node = make(3, "#text"); node.nodeValue = "" + text; return node; };
  document_.defaultView = window_;
  document_.body = document_.appendChild(document_.createElement("body"));
  document_.activeElement = document_.body;
  var root = document_.body.appendChild(document_.createElement("div"));
  window_.document = document_;
  window_.event = undefined;
  window_.addEventListener = function () {};
  window_.removeEventListener = function () {};
  ["AnimationEvent", "TransitionEvent", "CompositionEvent", "TextEvent", "HTMLIFrameElement"].forEach(function (name) { window_[name] = function () {}; });
  function later(task) { tasks.push(task); return tasks.length; }
  function soon(task) { microtasks.push(task); }
  function runMicrotasks() { while (microtasks.length) microtasks.shift()(); }
  function MessageChannel() { var one = { onmessage: null }; this.port1 = one; this.port2 = { postMessage: function () { later(function () { one.onmessage({}); }); } }; }
  function toText(node) {
    if (node.nodeType === 3) return node.nodeValue;
    var name = node.tagName.toLowerCase();
    return "<" + name + Object.keys(node.attributes).map(function (a) { return " " + a + "=" + node.attributes[a]; }).join("") + ">" + node.children.map(toText).join("") + "</" + name + ">";
  }
  function settle() {
    for (runMicrotasks(); tasks.length; runMicrotasks()) tasks.shift()();
    page.textContent = root.children.map(toText).join("");
  }
  function click(target) {
    var event = { type: "click", target: target, bubbles: true, cancelable: true, defaultPrevented: false, cancelBubble: false, eventPhase: 0, timeStamp: 1, isTrusted: true, button: 0,
      buttons: 0, preventDefault: function () { this.defaultPrevented = true; }, stopPropagation: function () { this.cancelBubble = true; } };
    var path = [];
    for (var node = target; node; node = node.parentNode) path.push(node);
    window_.event = event;
    for (var phase = 0; phase < 2; phase++) {
      path.reverse();
      path.forEach(function (node) {
        if (!event.cancelBubble) node.listeners.forEach(function (l) {
          if (l.type !== "click" || l.capture !== (phase === 0)) return;
          l.listener.call(node, event);
          runMicrotasks();
        });
      });
    }
    window_.event = undefined;
    settle();
  }
  Math.random = function () { return { toString: function () { return "0.random"; } }; };
  // After the script: what waits runs, and from then on each click of the visitor is one on the first element.
  function start() {
    settle();
    page.addEventListener("click", function () { click(root.firstChild); });
  }
  return {
    window: window_, document: document_, root: root, later: later, soon: soon, runMicrotasks: runMicrotasks, MessageChannel: MessageChannel, start: start, settle: settle, click: click,
    report: function (error) { throw error; }
  };
})(document.getElementById("button"));
