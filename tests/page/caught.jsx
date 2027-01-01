// An assignment that throws and is caught, so the variable keeps its value. React Compiler 1.0.0 loses it.
import { useState } from "react";

function Caught({ n }) {
  let a = 1;
  try { ({ a } = null); } catch {}
  return <p>{a + n}</p>;
}

function App() {
  const [n, setN] = useState(0);
  return <div onClick={() => setN(n < 3 ? n + 1 : 0)}><Caught n={n} /></div>;
}

export default <App />;
