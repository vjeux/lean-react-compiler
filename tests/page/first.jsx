// The first value of a Map. It keeps the Rules of React. React Compiler 1.0.0 remembers the iterator, and takes the next value out of it in each render.
import { useState } from "react";

function First({ users, title }) {
  const [first] = users.values();
  return <p>{title}: {first}</p>;
}

function App({ users }) {
  const [round, setRound] = useState(1);
  return <div onClick={() => setRound(round === 3 ? 1 : round + 1)}><First users={users} title={"Round " + round} /></div>;
}

export default <App users={new Map([[1, "Ada"], [2, "Grace"]])} />;
