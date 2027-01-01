// An app that shows what it's told to, for random.js. `TREES` has what it shows: the first two, and one further with each click on the line between them. `LOG` gets what happens in which
// order, `SHOWN` notes a task later what the page shows then, `SETTERS` gets functions that set a state, and `THROWS` says where something is thrown, and how often that goes well before.
import { Fragment, createContext, memo, useCallback, useContext, useEffect, useInsertionEffect, useLayoutEffect, useMemo, useReducer, useRef, useState } from "react";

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
  }
}

function App() {
  const [i, setI] = useState(0);
  return <div>{view(TREES[i])}<hr id="next" onClick={() => setI(i + 1)} />{view(TREES[i + 1])}</div>;
}

export default <App />;
