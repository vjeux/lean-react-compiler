// The app changes an array after it was a prop. That breaks a rule of React, and the page shows something else when its blocks are remembered.
import { useState } from "react";

function List({ items }) {
  return <ul>{items.map((item) => <li key={item}>{item}</li>)}</ul>;
}

function App({ items }) {
  const [count, setCount] = useState(0);
  const add = () => {
    if (count === 3) return;
    items.push("tea " + count);
    setCount(count + 1);
  };
  return <div onClick={add}><List items={items} /><p>{count}</p></div>;
}

export default <App items={["water"]} />;
