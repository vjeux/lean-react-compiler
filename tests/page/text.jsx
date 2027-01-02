// It shows how long the text of its own component is. So nobody can change that component, and the page has to stay as it is.
import { useState } from "react";

function App() {
  const [n, setN] = useState(0);
  return <p onClick={() => setN(1 - n)}>{n} {String(App).length}</p>;
}

export default <App />;
