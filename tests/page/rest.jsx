// What an app with libraries uses beside components and hooks (spec 003 FR10): classes, errors that somebody catches, elements as values, portals, stores, and what belongs to the head of a page.
// `SET` gets functions that change something, and `LOG` says what happens.
import * as React from "react";
import { Children, Component, Fragment, PureComponent, cloneElement, createContext, createElement, createRef, forwardRef, isValidElement, memo, useContext, useDebugValue, useEffect, useId,
  useImperativeHandle, useLayoutEffect, useRef, useState, useSyncExternalStore } from "react";
import { createPortal, flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { jsx } from "react/jsx-runtime";

const Theme = createContext("none");

/* ---- Classes, with all methods that React has for them ---- */

// In its methods it says what it does, but not in `render`: that runs once more after an error.
class Old extends Component {
  constructor(props) { super(props); this.state = { n: 0, last: props.x }; LOG("old is made with " + props.x); }
  componentWillMount() { LOG("old will mount"); }
  componentDidMount() { LOG("old did mount"); }
  componentWillReceiveProps(next) { LOG("old gets " + next.x + " after " + this.props.x); if (next.x !== this.props.x) this.setState({ last: next.x }); }
  shouldComponentUpdate(next, state) { LOG("should old update to " + next.x + state.n); return state.n !== 2; }
  componentWillUpdate(next, state) { LOG("old will update to " + next.x + state.n); }
  componentDidUpdate(before, state) { LOG("old did update from " + before.x + state.n); if (this.state.n === 4) this.setState({ n: 5 }); }
  componentWillUnmount() { LOG("old will unmount " + this.state.n); }
  render() { SET.old = this; return <p title={this.state.last}>{this.props.x}{this.state.n}{this.props.children}</p>; }
}

class New extends PureComponent {
  static defaultProps = { y: "default" };
  static contextType = Theme;
  static getDerivedStateFromProps(props, state) { LOG("new derives " + props.x + " " + JSON.stringify(state)); return props.x === state.last ? null : { last: props.x, changes: state.changes + 1 }; }
  state = { last: null, changes: 0, n: 0 };
  ref = createRef();
  getSnapshotBeforeUpdate(before, state) { LOG("new before the change: " + this.ref.current?.textContent); return "snapshot " + before.x + state.n; }
  componentDidUpdate(before, state, snapshot) { LOG("new did update, " + snapshot); }
  componentDidMount() { LOG("new did mount " + this.ref.current.textContent); }
  componentWillUnmount() { LOG("new will unmount " + this.context); }
  render() { SET.new = this; return <b ref={this.ref}>{this.props.x}{this.props.y}{this.state.changes}{this.state.n}{this.context}</b>; }
}

/* ---- Errors ---- */

class Boundary extends Component {
  state = { error: null };
  static getDerivedStateFromError(error) { LOG("derives from " + error.message); return { error: error.message }; }
  componentDidCatch(error) { LOG("did catch " + error.message); }
  render() { SET[this.props.name] = this; return this.state.error ? <i>{this.props.name}: {this.state.error}</i> : this.props.children; }
}

class Catcher extends Component {
  state = { error: null };
  componentDidCatch(error) { LOG("catcher caught " + error.message); this.setState({ error: error.message }); }
  render() { return this.state.error ? <i>caught {this.state.error}</i> : this.props.children; }
}

function Bad({ where }) {
  const [n, setN] = useState(0);
  SET["bad " + where] = setN;
  useLayoutEffect(() => {
    if (where === "layout" && n) throw new Error("layout " + n);
    return () => { if (where === "end" && n) throw new Error("end"); };
  }, [n]);
  useEffect(() => { LOG("bad effect " + n); if (where === "effect" && n) throw new Error("effect " + n); return () => LOG("bad effect ends " + n); }, [n]);
  if (where === "render" && n) throw new Error("render " + n);
  return <em ref={(node) => { if (where === "ref" && n && node) throw new Error("ref"); }}>{where}{n}</em>;
}

// A root of its own, which says what goes wrong in it.
function Nested() {
  const ref = useRef(null);
  useEffect(() => {
    const options = { identifierPrefix: "nested-" };
    for (const name of ["onUncaughtError", "onCaughtError", "onRecoverableError"]) options[name] = (error) => LOG(name + " " + error.message + " " + error.cause?.message);
    const root = createRoot(ref.current, options);
    root.render(<><Ids /><Boundary name="in nested"><Bad where="nested" /></Boundary></>);
    SET.nested = (x) => root.render(x ? <Boundary name="in nested"><Once />{x}<Bad where="render" /></Boundary> : <Bad where="ref" />);
    return () => { queueMicrotask(() => root.unmount()); };
  }, []);
  return <div ref={ref} />;
}
let isFirstTime = true;
const Once = () => { if (isFirstTime) { isFirstTime = false; throw new Error("only the first time"); } return "fine"; };

/* ---- Elements as values ---- */

const Names = ({ children }) => (
  <ul>{Children.map(children, (child, i) => {
    if (isValidElement(child)) return cloneElement(child, { title: i + (child.props.title || ""), key: child.key === "b" ? "other" : undefined }, ...(i === 1 ? [child.props.children, "!"] : []));
    return child === null ? <li key="null">none</li> : [<li key="x">{child}</li>, <li key="y/z">{child}</li>];
  })}</ul>
);

function Kinds() {
  const [n, setN] = useState(0);
  SET.kinds = setN;
  const all = [<li key="a">a</li>, n % 2 ? <li key="b">b</li> : null, "text", [<li key="a">in</li>, n], n % 3 === 2 ? undefined : <li title="t">last</li>];
  const keys = Children.toArray(all).map((x) => x.key ?? x).join(" ");
  return (
    <div title={keys}>
      {Children.count(all)}<Names>{all}</Names><Names><li>one</li></Names>{createElement("p", { key: "k", className: "c" + n, __self: 1 }, n, "b")}{createElement(New, { x: n })}
      {createElement(Fragment, null, createElement("u", null, "u"))}
    </div>
  );
}

// What somebody sees who looks at an element, and what comes of a copy of it. `jsx` and `createElement` are values here.
const nameOf = ({ type }) => type.name || type;
const Seen = ({ children }) => (
  <pre>{Children.map(children, (x) => JSON.stringify(x) + nameOf(x) + Object.keys(x))}{Children.map(children, (x) => ({ ...x, props: { ...x.props, title: "a copy" } }))}{children}</pre>
);
const Tab = ({ title }) => <u>{title}</u>, makers = [jsx, React.createElement];
function Values() {
  const [n, setN] = useState(0);
  SET.values = setN;
  return (
    <div>
      <Seen><label className={"c" + n} htmlFor="x" tabIndex={n} style={{ color: "red" }}>a{n}<b strokeWidth={2}>in</b></label><Tab key="k" title={n} /></Seen>
      {makers.map((make, i) => make("i", { key: i, className: "m" + n, children: "x" }))}
    </div>
  );
}

/* ---- Refs, ids, stores ---- */

const Input = forwardRef(function Input({ label, ...rest }, ref) {
  useImperativeHandle(ref, () => ({ label, n: rest["data-n"] }), [label]);
  return <label {...rest}>{label}{Object.keys(rest).join()}</label>;
});
const Inner = forwardRef((props, ref) => <s ref={ref} {...props} />), MemoInner = memo(Inner), Never = memo(({ x }) => x, () => true);
const Ids = () => { const a = useId(), b = useId(); useDebugValue(a); return <p id={a} title={b} />; };

function Refs() {
  const [n, setN] = useState(0), a = useRef(null), b = useRef(null), c = useRef(null);
  SET.refs = setN;
  useEffect(() => { LOG("refs " + JSON.stringify(a.current) + " " + b.current?.tagName + " " + (c.current instanceof New)); });
  return (
    <div>
      <Input label={"l" + (n >> 1)} data-n={n} ref={n === 3 ? null : a} /><MemoInner ref={b} title={n % 2 ? "x" : undefined}>s</MemoInner><New x="ref" ref={n === 2 ? undefined : c} /><Never x={n} />
      <Ids />{n > 1 && <Ids />}
    </div>
  );
}

const store = {
  value: 0,
  all: new Set(),
  subscribe(f) { LOG("subscribes"); store.all.add(f); return () => { LOG("unsubscribes"); store.all.delete(f); }; },
  set(x) { store.value = x; [...store.all].forEach((f) => f()); },
};
// React as an object that somebody copies, as libraries do for versions that don't have everything.
const { useSyncExternalStore: read = useSyncExternalStore } = { ...React };
function Store({ by }) {
  const x = read(store.subscribe, () => store.value % by);
  useEffect(() => { LOG("store " + by + " has " + x); if (store.value === 7) store.set(8); }, [x]);
  SET.store = (x) => store.set(x);
  return x;
}

/* ---- Portals, and what is shown at once ---- */

function Portals() {
  const [n, setN] = useState(0), [host] = useState(() => document.body.appendChild(document.createElement("section")));
  SET.portals = setN;
  useLayoutEffect(() => { LOG("in the portal: " + host.textContent + " " + host.children.length); });
  const inside = <Theme.Provider value="portal"><button id="in-portal" onClick={() => { LOG("click in the portal"); setN((n) => n + 1); }}>{n}</button><New x="p" /></Theme.Provider>;
  return (
    <div onClick={(event) => LOG("click outside: " + event.target.tagName + " " + event.currentTarget.tagName)} onClickCapture={() => LOG("click on its way down")}>
      {n < 3 && createPortal(inside, n === 2 ? document.body : host)}<i>{n}</i>
    </div>
  );
}

function Flush() {
  const [n, setN] = useState(0), ref = useRef(null);
  SET.flush = () => { const x = flushSync(() => { setN(n + 1); return "value"; }); LOG("flushSync gives " + x + ", and the page has " + ref.current.textContent); };
  return <q ref={ref}>{n}</q>;
}

/* ---- The head of the page, scripts and keys ---- */

function Head() {
  const [n, setN] = useState(0), more = n % 2 ? { name: "b", content: "c" + n } : { property: "p", content: "d" };
  SET.head = setN;
  return (
    <div>
      <title>{"title " + n}</title>{n % 3 !== 1 && <meta name="m" content={n} />}<link rel="icon" href={"data:," + n} /><link rel="stylesheet" href="data:text/css," />{createElement("meta", more)}
      {n > 1 && <title>second</title>}{n === 3 && <title>a{n}b</title>}<meta itemProp="x" content="here" /><svg width={10}><title>in an svg {n}</title><path d="M0 0" /></svg>
      <noscript>{n % 2 ? "no " + n : <b>x</b>}</noscript><script data-n={n} dangerouslySetInnerHTML={{ __html: "LOG('a script runs')" }} /><style>{".x" + n + " { color: red }"}</style>
    </div>
  );
}

const Keys = () => <input id="keys" onKeyPress={({ key, charCode, keyCode, which }) => LOG(`press ${key} ${charCode} ${keyCode} ${which}`)} onKeyDown={({ key, keyCode }) => LOG(`down ${key} ${keyCode}`)} />;

function All() {
  const [i, setI] = useState(0), [theme, setTheme] = useState("t0");
  SET.show = setI;
  SET.theme = setTheme;
  return (
    <Theme.Provider value={theme}>{[
      <Old key="old" x={i >> 1}><i>{i}</i></Old>, <New key="new" x={i % 3} />,
      i === 4 ? null : <Boundary key="render" name="in render"><Bad where="render" /><u>beside</u></Boundary>, <Boundary key="layout" name="in layout"><Bad where="layout" /></Boundary>,
      <Boundary key="effect" name="in effect"><Bad where="effect" /></Boundary>, <Catcher key="ref"><Bad where="ref" /></Catcher>, <Boundary key="end" name="at the end"><Catcher><Bad where="end" /></Catcher></Boundary>,
      <Nested key="nested" />, <Kinds key="kinds" />, <Values key="values" />, <Refs key="refs" />, <Store key="store" by={3} />, <Store key="other store" by={100} />, <Portals key="portals" />,
      <Flush key="flush" />, i === 5 ? null : <Head key="head" />, <Keys key="keys" />,
    ]}</Theme.Provider>
  );
}

export default <All />;
