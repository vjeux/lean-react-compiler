// The fields of a form, the focus, styles and attributes, for fields.js. `LOG` gets what happens.
import { useEffect, useRef, useState } from "react";

const say = (...all) => LOG(all.map((x) => typeof x === "string" ? x : JSON.stringify(x)).join(" "));

function Text({ upper, ...rest }) {
  const [text, setText] = useState("");
  const onChange = (event) => {
    say("change", rest.id, event.type, event.target.value, event.nativeEvent.type);
    setText(upper ? event.target.value.toUpperCase() : event.target.value);
  };
  return <input value={text} onChange={onChange} {...rest} />;
}

// What the user writes isn't always taken.
function Limited() {
  const [text, setText] = useState("ab");
  return <><input id="limited" value={text} onChange={(event) => { if (event.target.value.length < 5) setText(event.target.value); }} /><i>{text}</i></>;
}

const Fixed = () => <input id="fixed" value="fix" onChange={(event) => say("fixed", event.target.value)} />;

function Count() {
  const [n, setN] = useState(1);
  const onChange = ({ target: { value } }) => { say("count", value); setN(value === "" ? "" : Number(value)); };
  return <><input id="count" type="number" value={n} onChange={onChange} /><i>{String(n)}</i></>;
}

function Checks() {
  const [isOn, setOn] = useState(false), [radio, setRadio] = useState("a");
  return (
    <div onChange={(event) => say("around", event.target.id)}>
      <input id="check" type="checkbox" checked={isOn} onChange={(event) => { say("check", event.target.checked); setOn(event.target.checked); }} />
      <input id="stuck" type="checkbox" checked onChange={(event) => say("stuck", event.target.checked)} />
      <input id="free" type="checkbox" defaultChecked />
      {["a", "b", "c"].map((name) => <input key={name} id={"radio-" + name} type="radio" name="radio" value={name} checked={radio === name}
        onChange={(event) => { say("radio", name); if (name !== "c") setRadio(event.target.value); }} />)}
      <b>{radio}{String(isOn)}</b>
    </div>
  );
}

function Choices() {
  const [one, setOne] = useState("b"), [many, setMany] = useState(["1", "3"]), [isMultiple, setMultiple] = useState(false);
  const choose = (event) => {
    const all = [...event.target.selectedOptions].map((option) => option.value);
    say("many", all);
    setMany(all);
  };
  return (
    <div>
      <select id="one" value={one} onChange={(event) => { say("one", event.target.value); if (event.target.value !== "c") setOne(event.target.value); }}>
        <option value="a">A</option><option value="b">B</option><option value="c">C</option>
      </select>
      <select id="many" multiple value={many} onChange={choose}>{["1", "2", "3"].map((name) => <option key={name}>{name}</option>)}</select>
      <select id="free-one" defaultValue="2" multiple={isMultiple}><option>1</option><option>2</option></select>
      <button id="multiple" type="button" onClick={() => setMultiple(!isMultiple)}>{one}</button>
    </div>
  );
}

function Areas() {
  const [text, setText] = useState("one\ntwo");
  const onChange = (event) => { say("area", event.target.value); setText(event.target.value.replace("z", "")); };
  return <><textarea id="area" rows={2} value={text} onChange={onChange} /><textarea id="free-area" defaultValue="free" /></>;
}

function Focus() {
  const ref = useRef(null), [n, setN] = useState(0);
  useEffect(() => { say("effect", document.activeElement?.id); });
  const onKeyDown = (event) => {
    say("down", event.key);
    if (event.key !== "Enter") return;
    setN(n + 1);
    ref.current.focus();
  };
  return (
    <div onFocus={(event) => say("focus", event.type, event.target.id, event.relatedTarget?.id ?? null)} onBlur={(event) => say("blur", event.type, event.target.id)}>
      <input id="first" autoFocus onKeyDown={onKeyDown} /><input id="second" ref={ref} readOnly={n > 1} disabled={n > 2} placeholder={"n" + n} />
    </div>
  );
}

const Hover = () => (
  <div id="outer" onMouseEnter={(event) => say("enter outer", event.type, event.target.id)} onMouseLeave={(event) => say("leave outer", event.target.id, event.relatedTarget?.id ?? null)}>
    <p id="middle" onMouseEnter={() => say("enter middle")} onMouseLeave={() => say("leave middle")} onPointerEnter={(event) => say("pointer", event.pointerType)}>
      <b id="inner" onMouseEnter={() => say("enter inner")} onMouseOver={(event) => say("over", event.target.id)}>hover</b>
    </p>
  </div>
);

const styles = [{ color: "red", padding: 4, "--x": 1, lineHeight: 2 }, { color: "blue", marginTop: 0, "--x": " 2", float: "left" }, null, { opacity: 0.5, width: "3em", padding: true }];

function Styles() {
  const [n, setN] = useState(0);
  return (
    <p id="styles" style={styles[n % 4]} hidden={n % 3 === 2} className={n % 2 ? "x" : undefined} data-n={n % 2 === 0} tabIndex={n % 2 ? 0 : undefined} contentEditable={n === 9}
      suppressContentEditableWarning onClick={() => setN(n + 1)}>s{n}</p>
  );
}

function Links() {
  const [n, setN] = useState(0);
  return (
    <div onClick={(event) => { event.preventDefault(); setN(n + 1); }}>
      <a id="link" href={["#a", "javascript:alert(1)", "", null, "/b?c=d"][n % 5]} download={[true, "x.txt", false][n % 3]}>link {n}</a>
      <img alt="" src={n % 2 ? "data:," : undefined} width={n} />
    </div>
  );
}

function Html() {
  const [n, setN] = useState(0);
  return <div id="html" onClick={() => setN(n + 1)} dangerouslySetInnerHTML={n % 3 === 2 ? undefined : { __html: `<b>x${n >> 1}</b>` }} />;
}

function Swap() {
  const [n, setN] = useState(0);
  return <div id="swap" onClick={() => setN(n + 1)}>{n % 3 === 0 ? <b dangerouslySetInnerHTML={{ __html: "<i>h</i>" }} /> : n % 3 === 1 ? <b>text {n}</b> : <b />}</div>;
}

function Svg() {
  const [n, setN] = useState(0);
  return (
    <svg id="svg" viewBox="0 0 10 10" width={20} onClick={() => setN(n + 1)}>
      <circle cx={n} cy={2} r={3} strokeWidth={n} fillOpacity={0.5} className="c" /><foreignObject width={5} height={5}><div>in {n}</div></foreignObject><use xlinkHref="#x" />
    </svg>
  );
}

function Form() {
  const [n, setN] = useState(0);
  return (
    <form id="form" onSubmit={(event) => { event.preventDefault(); say("submit", event.nativeEvent.submitter?.id ?? null); setN(n + 1); }} onReset={() => say("reset")} noValidate={n % 2 === 1}>
      <input id="in-form" name="q" defaultValue="d" required /><button id="send" disabled={n === 2} name="go" value={n}>send {n}</button><button id="clear" type="reset">clear</button>
    </form>
  );
}

// The field that has the focus moves, and keeps it.
function Moves() {
  const [names, setNames] = useState(["x", "y", "z"]);
  const onKeyDown = (event) => { if (event.key === "ArrowUp") setNames([...names.slice(1), names[0]]); };
  return <div onBlur={(event) => say("blur", event.target.id)} onKeyDown={onKeyDown}>{names.map((name) => <label key={name}>{name}<input id={"move-" + name} defaultValue={name + "123"} /></label>)}</div>;
}

function Typed() {
  const [type, setType] = useState("text");
  const next = { text: "password", password: "range", range: "text" };
  return <><input id="typed" type={type} value="5" onChange={() => {}} name={type === "text" ? "n" : undefined} /><button id="retype" type="button" onClick={() => setType(next[type])}>{type}</button></>;
}

function Details() {
  const [n, setN] = useState(0);
  return (
    <details open={n % 2 === 1} onToggle={(event) => { say("toggle", event.target.open); }}>
      <summary id="summary" onClick={() => say("summary")}>more</summary><video id="video" muted={n % 2 === 0} controls onClick={() => setN(n + 1)} />
    </details>
  );
}

const others = [{ title: "a", disabled: true }, { title: "b", "data-k": 1 }, {}, { onClick: () => say("own"), children: "own" }];

function Spread(props) {
  const [n, setN] = useState(0);
  return <button id="spread" type="button" onMouseDown={() => setN(n + 1)} {...props} {...others[n % 4]} />;
}

function Computed() {
  const [n, setN] = useState(0), Tag = ["b", "i", "section"][n % 3];
  return <Tag id="computed" htmlFor="x" className={"k" + n} onClick={() => setN(n + 1)}>{n}</Tag>;
}

export default (
  <div>
    <Text id="plain" /><Text id="upper" upper /><Limited /><Fixed /><Count /><Checks /><Choices /><Areas /><Focus /><Hover /><Styles /><Links /><Html /><Swap /><Svg /><Form /><Moves /><Typed />
    <Details /><Spread className="s">first</Spread><Computed />
  </div>
);
