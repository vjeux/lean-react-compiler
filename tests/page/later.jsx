// It has something of React that isn't done without it yet.
import { useDeferredValue, useState } from "react";

function App() {
  const [n, setN] = useState(0), later = useDeferredValue(n);
  return <p onClick={() => setN(1 - n)}>{n} {later}</p>;
}

export default <App />;
