// Context, memo, a reducer, refs, effects before and after the page is shown, and a hook of its own.
import { createContext, memo, useCallback, useContext, useEffect, useLayoutEffect, useMemo, useReducer, useRef, useState } from "react";

const Theme = createContext("light");

const Row = memo(function Row({ item, onToggle }) {
  const theme = useContext(Theme);
  return <li title={theme} onClick={() => onToggle(item.id)}>{item.isDone ? <s>{item.text}</s> : item.text}</li>;
});

function useRenders() {
  const renders = useRef(0);
  useEffect(() => { renders.current = (renders.current + 1) % 3; });
  return renders;
}

function reducer(items, action) {
  switch (action.type) {
    case "toggle": return items.map((item) => item.id === action.id ? { ...item, isDone: !item.isDone } : item);
    default: throw new Error("Unknown action");
  }
}

function App() {
  const [items, dispatch] = useReducer(reducer, [{ id: 1, text: "tea", isDone: false }, { id: 2, text: "milk", isDone: true }]);
  const [theme, setTheme] = useState("light");
  const left = useMemo(() => items.filter((item) => !item.isDone).length, [items]);
  const toggle = useCallback((id) => dispatch({ type: "toggle", id }), []);
  const renders = useRenders();
  const title = useRef(null);
  useLayoutEffect(() => { title.current.setAttribute("title", left + " left"); }, [left]);
  const next = () => {
    toggle(1);
    if (left === 0) setTheme((old) => old === "light" ? "dark" : "light");
  };
  return (
    <Theme.Provider value={theme}>
      <div onClick={next}>
        <h1 ref={title}>{theme}, {left} left</h1>
        <ul>{items.map((item) => <Row key={item.id} item={item} onToggle={toggle} />)}</ul>
      </div>
    </Theme.Provider>
  );
}

export default <App />;
