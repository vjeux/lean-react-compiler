// An app that shows what it's told to, for random.js. `TREES` has what it shows: the first two, and one further with each click on the line between them. `LOG` gets what happens in which
// order, `SHOWN` notes a task later what the page shows then, `SETTERS` gets functions that set a state, and `THROWS` says where something is thrown, and how often that goes well before.
// `AWAY` has the elements for portals.
import { Children, Component, Fragment, PureComponent, cloneElement, createContext, createElement, forwardRef, isValidElement, memo, useCallback, useContext, useEffect, useImperativeHandle,
  useInsertionEffect, useLayoutEffect, useMemo, useReducer, useRef, useState, useSyncExternalStore } from "react";
import { createPortal, flushSync } from "react-dom";

const Theme = createContext("none");

let count = 0;
const may = (where) => { if (THROWS[0] === where && count++ >= THROWS[1]) throw new Error("thrown in " + where); };

function useAll(name, needs) {
  useEffect(() => { LOG("effect " + name); return () => LOG("effect ends " + name); }, needs);
  useLayoutEffect(() => { LOG("layout " + name); return () => LOG("layout ends " + name); }, needs);
  useInsertionEffect(() => { LOG("insertion " + name); return () => LOG("insertion ends " + name); }, needs);
}

function Leaf({ text, children }) {
  const [n, setN] = useState(() => 0), [m, dispatch] = useReducer((m, by) => m + by, 1, (x) => x * 2), renders = useRef(0);
  SETTERS.push([renders, (k) => [() => setN((x) => x + 1), () => dispatch(1), () => dispatch(0), () => { setN(5); setN((x) => x + 1); dispatch(2); }][k % 4]()]);
  useAll(text + n, [text, n]);
  useEffect(() => { renders.current++; });
  useEffect(() => { if (n === 2) setN(3); }, [n]);
  useLayoutEffect(() => { if (m === 4) dispatch(1); }, [m]);
  useLayoutEffect(() => { SHOWN("after the layout effect"); }, [n]);
  if (n === 7) setN(8);
  const title = useMemo(() => text + n, [text, n]), first = useCallback(() => n, [text]);
  return <i title={title}>{text}{n}{m}{first()}{children}</i>;
}

const Reader = memo(function Reader({ text }) {
  const theme = useContext(Theme), [n, setN] = useState(0);
  SETTERS.push([setN, () => setN(n + 1)]);
  useAll("reader " + theme, [theme]);
  return <u title={theme}>{text}{n}</u>;
});

function Giver({ text, children }) {
  const [x, setX] = useState(text);
  SETTERS.push([setX, () => setX((x) => x + "!")]);
  return <Theme.Provider value={x}>{children}</Theme.Provider>;
}

function Box({ text, children }) {
  const [n, setN] = useState(0);
  const say = (what) => (event) => {
    LOG([text + n, what, event.type, event.currentTarget.tagName, event.target.tagName, event.isPropagationStopped(), event.isDefaultPrevented()].join(" "));
    if (what === "up" || text === "t0") setN((x) => x + 1);
    else setN(n); // nothing new
    SHOWN("after the listener");
    if (text === "t1") event.stopPropagation();
    if (text === "t2") event.preventDefault();
    may("listener");
  };
  return <p className={text} data-n={n > 1} aria-label={n > 2 ? null : n} onClick={say("up")} onClickCapture={n % 3 ? say("down") : undefined}>{[n]}{children}</p>;
}

function Thrower({ children }) {
  const [n, setN] = useState(0);
  SETTERS.push([setN, () => setN((x) => { if (THROWS[0] === "update" && x >= THROWS[1]) throw new Error("thrown in update"); return x + 1; })]);
  useInsertionEffect(() => { LOG("thrower's insertion " + n); may("insertion"); return () => { LOG("thrower's insertion ends " + n); may("insertion ends"); }; }, [n]);
  useLayoutEffect(() => { LOG("thrower's layout " + n); may("layout"); return () => { LOG("thrower's layout ends " + n); may("layout ends"); }; }, [n]);
  useEffect(() => { LOG("thrower's effect " + n); may("effect"); return () => { LOG("thrower's effect ends " + n); may("effect ends"); }; });
  if (THROWS[0] === "render" && n >= THROWS[1]) throw new Error("thrown in render");
  return <em ref={(node) => { LOG("thrower's ref " + !!node); return () => { LOG("thrower's ref ends"); may("ref ends"); }; }}>{n}{children}</em>;
}

// A class with the methods that React has for one. What it says while it renders isn't in the log: after an error React renders once more.
class Classy extends Component {
  state = { n: 0, m: 0 };
  static contextType = Theme;
  constructor(props) {
    super(props);
    SETTERS.push([this, (k) => [() => this.setState({ n: this.state.n + 1 }), () => this.setState((state) => ({ n: state.n + 1 }), () => LOG("class set " + this.state.n)), () => this.forceUpdate(),
      () => { this.setState({ m: this.state.m + 1 }); this.setState({ n: 3 }); this.setState(null); }][k % 4]()]);
  }
  shouldComponentUpdate(next, state) { return next.text !== "t1" || state.n !== 1; }
  getSnapshotBeforeUpdate(before, state) { return before.text + state.n; }
  componentDidMount() { LOG("class mounts " + this.props.text + this.context); may("did mount"); }
  componentDidUpdate(before, state, snapshot) {
    LOG("class updates " + snapshot + " to " + this.props.text + this.state.n);
    may("did update");
    if (this.state.n === 2) this.setState({ n: 5 });
  }
  componentWillUnmount() { LOG("class goes " + this.props.text + this.state.n); may("will unmount"); }
  render() { return <dl title={this.context}>{this.props.text}{this.state.n}{this.state.m}{this.props.children}</dl>; }
}

class Pure extends PureComponent {
  state = {};
  static defaultProps = { text: "default" };
  static getDerivedStateFromProps({ text }, { last, changes = 0 }) { return last === text ? null : { last: text, changes: changes + 1 }; }
  componentDidUpdate() { LOG("pure updates " + this.state.changes); }
  componentWillUnmount() { LOG("pure goes"); }
  render() { return <code>{this.state.changes}{this.props.children}</code>; }
}

// Shows what went wrong in it, until it gets another text.
class Boundary extends Component {
  state = { message: null, text: null };
  static getDerivedStateFromError(error) { return { message: error.message }; }
  static getDerivedStateFromProps({ text }, state) { return state.text === text ? null : { text, message: null }; }
  componentDidCatch(error) { LOG("boundary caught " + error.message); }
  componentWillUnmount() { LOG("boundary goes " + this.state.message); }
  // what is shown then can be the same component as before
  render() { return this.state.message ? <Wrap>{this.state.message}</Wrap> : this.props.children; }
}

class Catcher extends Component {
  state = { message: null };
  componentDidCatch(error) { LOG("catcher caught " + error.message); if (this.props.text !== "t2") this.setState({ message: error.message }); }
  render() { return this.state.message ? <b>caught {this.state.message}</b> : this.props.children; }
}

const Framed = forwardRef(function Framed({ text, children }, ref) {
  useImperativeHandle(ref, () => ({ text }), [text]);
  useAll("framed " + text, [text]);
  return <q>{children}</q>;
});

function Holder({ text, children }) {
  const ref = useRef(null), instance = useRef(null);
  useLayoutEffect(() => { LOG("holder " + ref.current?.text + " " + (instance.current instanceof Pure)); });
  return <Framed text={text} ref={text === "t2" ? undefined : ref}><Pure ref={text === "t1" ? (x) => { LOG("pure ref " + (x && x.state.changes)); } : instance} text={text}>{children}</Pure></Framed>;
}

// Looks at its children and changes them.
const Changer = ({ text, children }) => <menu title={Children.toArray(children).map((x) => x.key ?? x).join(" ") + Children.count(children)}>{Children.map(children, (child, i) => {
  if (!isValidElement(child)) return child === null ? "none" : [<u key="a/b">{child}</u>, createElement("u", { key: "=", lang: "x" + i }, i, "!")];
  return child.type === "li" ? cloneElement(child, { title: i + (child.props.title || "") }, child.props.children, "+") : cloneElement(child, { key: child.key === "k1" ? "k1" : undefined });
})}</menu>;

const Away = ({ text, children }) => <ol onClick={(event) => LOG("around the portal " + event.target.tagName)}>{createPortal(<Theme value={"away " + text}>{children}<Reader text="in portal" /></Theme>, AWAY[text], text)}</ol>;

const store = { value: 0, all: [] };
const subscribe = (f) => { LOG("subscribes"); store.all = [...store.all, f]; return () => { LOG("unsubscribes"); store.all = store.all.filter((g) => g !== f); }; };
function Store({ text }) {
  const value = useSyncExternalStore(subscribe, () => text === "t1" ? store.value % 2 : store.value), [n, setN] = useState(0);
  SETTERS.push([setN, (k) => { if (k % 2) flushSync(() => setN((x) => x + 1)); store.value++; store.all.forEach((f) => f()); LOG("store told " + n); }]);
  useAll("store " + value, [value]);
  return <var>{value}{n}</var>;
}

function Many({ items }) { useAll("many", []); return items; }

function Wrap({ children }) { useAll("wrap"); return children; }

// It sets a state while it runs, when its property has changed.
function Follower({ of }) {
  const [x, setX] = useState(of);
  if (x !== of) setX(of);
  return <><b ref={(node) => { LOG("ref " + !!node); }}>{of}</b>{x}</>;
}

function view(tree) {
  if (tree === null || typeof tree !== "object") return tree;
  if (Array.isArray(tree)) return tree.map(view);
  const { type, key, text } = tree, inner = view(tree.inner);
  switch (type) {
    case "item": return <li key={key} onClick={() => LOG("item " + key)}>{inner}</li>;
    case "item without a key": return <li>{inner}</li>;
    case "around": return <p key={key} title={text}>a{inner}b</p>;
    case "two": return <div key={key}><span>{inner}</span>{view(tree.other)}</div>;
    case "list in an element": return <ul key={key}>{[inner]}</ul>;
    case "fragment": return <>{inner}<hr /></>;
    case "fragment around a list": return <>{inner}</>;
    case "fragment with a key": return <Fragment key={key}>{inner}</Fragment>;
    case "leaf": return <Leaf key={key} text={text}>{inner}</Leaf>;
    case "many": return <Many {...{ key, items: inner }} />;
    case "wrap": return <Wrap key={key}>{inner}</Wrap>;
    case "follower": return <Follower key={key} of={text} />;
    case "box": return <Box key={key} text={text}>{inner}</Box>;
    case "reader": return <Reader key={key} text={text} />;
    case "giver": return <Giver key={key} text={text}>{inner}</Giver>;
    case "given": return <Theme key={key} value={text}>{inner}<Theme.Consumer>{(theme) => <s>{theme}</s>}</Theme.Consumer></Theme>;
    case "thrower": return <Thrower key={key}>{inner}</Thrower>;
    case "class": return <Classy key={key} text={text}>{inner}</Classy>;
    case "pure": return <Pure key={key} text={text === "t0" ? undefined : text}>{inner}</Pure>;
    case "boundary": return <Boundary key={key} text={text}>{inner}</Boundary>;
    case "catcher": return <Catcher key={key} text={text}>{inner}</Catcher>;
    case "holder": return <Holder key={key} text={text}>{inner}</Holder>;
    case "changer": return <Changer key={key} text={text}>{inner}</Changer>;
    case "away": return <Away key={key} text={text}>{inner}</Away>;
    case "store": return <Store key={key} text={text} />;
  }
}

function App() {
  const [i, setI] = useState(0);
  return <div>{view(TREES[i])}<hr id="next" onClick={() => setI(i + 1)} />{view(TREES[i + 1])}</div>;
}

export default <App />;
