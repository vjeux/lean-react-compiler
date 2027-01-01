// A component that tells 0 and -0 apart. React Compiler 1.0.0 compares with ===, for which they are the same.
import { useState } from "react";

function Zero({ x }) {
  const box = { x };
  return <p>{String(1 / box.x)}</p>;
}

function App() {
  const [x, setX] = useState(0);
  return <div onClick={() => setX(-x)}><Zero x={x} /></div>;
}

export default <App />;
