// What a page needs in place of React when its components were compiled with `react-compiler --direct` (spec 003).
//
// A piece of JSX is a template and its values here: `<p title={a}>Hi {b}</p>` is `element(t, [a, b])`, and `t` is `["p", { title: 0 }, ["Hi ", 1]]`. A number stands for the value with this number,
// a text for itself, and an array for an element within this one.
//
// A place is where React has a fiber: a text, an element, a list or a component that is in the page. It has
// - `up`, the place around it, and `places`, those within it, in their order, each with its `index` there,
// - `value`, what is shown there, and `kind`, what that is: Text, List, the name of an element, or a component,
// - `key`, and `at`, which child it was of all that could have been there,
// - `node`, when it's a text or an element, and `hooks`, when it's a component.
//
// As in React, an update has two parts. First the components run, and what has to change in the page is only noted (`changes`). Then it's done at once, and the effects run.
//
// This does what React does for programs that keep its rules, in the same order. One thing is simpler: when a state is set to what it is in an event, and to something else when there is none,
// React does that update in two steps, and its effects don't wait until the page is shown.
//
// The check of a page (spec 003 FR1) ends only when the same states come again. So nothing here may grow with what has happened so far.

/** JSX: a template with its values, or a component with its properties. */
export const element = (type, values, key) => ({ type, values, key: key === undefined ? null : "" + key });

/** The same for a component that gets `{...properties}`. There can be a key in them, too. */
export const spread = (type, { key: own, ...values }, key) => element(type, values, own === undefined ? key : own);

export const Fragment = {};

export const StrictMode = ({ children }) => children;

const Text = 1, List = 2;

// What a value is as a child, or nothing.
const kindOf = (value) => {
  if (typeof value === "string" || typeof value === "number" || typeof value === "bigint") return value === "" ? 0 : Text;
  if (typeof value !== "object" || !value) return 0;
  const { type } = value;
  return !type || type === Fragment ? List : Array.isArray(type) ? type[0] : type;
};

/* ---- What an update does to the page ---- */

let changes = [], layoutEffects = [], hasRemoved = false;

const hostOf = (place) => {
  while (!place.node) place = place.up;
  return place;
};

// React stops a component that always sets its own state, and updates that lead to one another without an end. Its errors have a number.
const error = (number) => new Error(`Minified React error #${number}; visit https://react.dev/errors/${number} for the full message or use the non-minified dev environment for full errors and additional helpful warnings.`);

const nodesOf = (place, use) => place.node ? use(place.node) : place.places.forEach((inner) => nodesOf(inner, use));

const firstNode = (place) => {
  if (!place.isPlaced || place.node) return place.isPlaced && place.node;
  for (const inner of place.places) {
    const node = firstNode(inner);
    if (node) return node;
  }
};

const insert = (place) => {
  const host = hostOf(place.up);
  let at = place, before;
  // what comes after it, when that is in the page already
  do {
    const { places } = at.up;
    for (let i = at.index + 1; i < places.length && !before; i++) before = firstNode(places[i]);
    at = at.up;
  } while (!before && at !== host);
  place.isPlaced = true;
  nodesOf(place, (node) => host.node.insertBefore(node, before || null));
};

const put = (place) => { if (!place.isPlaced) changes.push(() => insert(place)); };

// `host` is the element that it's taken out of, unless that goes as well.
const remove = (place, host) => {
  const { node } = place;
  place.up = null;
  place.onRemove?.(place);
  place.places.forEach((inner) => remove(inner, node ? null : host));
  if (node && host) host.removeChild(node);
};

/* ---- What is shown in a place ---- */

// `isNew` says that nothing of it is in the page yet.
const show = (place, value, isNew) => {
  const old = place.value, { kind } = place, { isSame } = kind;
  if (!isNew && (Object.is(old, value) || isSame && isSame(old.values, value.values))) {
    visit(place);
    return put(place);
  }
  place.value = value;
  place.isBelow = false;
  if (kind === Text) {
    if (isNew) place.node = documentOf(hostOf(place.up).node).createTextNode(value);
    else changes.push(() => { place.node.nodeValue = value; });
    put(place);
  } else if (typeof kind === "string") showElement(place, value, old, isNew);
  else if (typeof kind === "function" || isSame) run(place, true, isNew);
  else {
    kind.show?.(place, value, old);
    showChildren(place, value.type ? value.values.children : value, isNew);
    put(place);
  }
};

const valueIn = ({ type, values }, name) => typeof type[1][name] === "number" ? values[type[1][name]] : type[1][name];

const hasHtml = (element) => element && valueIn(element, "dangerouslySetInnerHTML")?.__html != null;

// The document that a place is in. It can be that of another window.
const documentOf = (node) => node.ownerDocument || node;

// How an element is made, and what the fields of a form do beside their attributes. `svg` and `forms` change these.
let create = (tag, around) => documentOf(around).createElement(tag);
const fields = {};

const showElement = (place, element, old, isNew) => {
  const { type, values } = element, [tag, properties, children] = type, field = fields[tag], node = place.node ||= create(tag, hostOf(place.up).node);
  if (isNew) field?.begin?.(node, (name) => valueIn(element, name));
  if (hasHtml(old) && !hasHtml(element)) changes.push(() => { node.textContent = ""; });
  const all = children.map((child) => typeof child === "number" ? values[child] : Array.isArray(child) ? { type: child, values, key: null } : child);
  // For React the text of an element that has nothing else in it is no child. It's another one as soon as something is beside it.
  const isText = all.length === 1 && kindOf(all[0]) === Text;
  if (isText !== place.isText) place.places.forEach((inner) => { inner.kind = 0; });
  place.isText = isText;
  if (all.length === 1) showChildren(place, all[0], isNew);
  else showList(place, all, isNew);
  if (isNew) place.places.forEach((inner) => nodesOf(inner, (child) => node.appendChild(child)));
  put(place);
  const change = (name, use) => {
    const value = valueIn(element, name), before = old && valueIn(old, name);
    if (value !== before && (value != null || before != null)) use(value, before);
  };
  for (const name in { ...properties, ...old?.type[1] }) if (name !== "ref" && !field?.names.includes(name)) change(name, (value, before) => {
    if (!isNew) changes.push(() => write(node, name, value, before));
    else if (value != null) write(node, name, value);
  });
  if (field) {
    const valuesOf = (element) => Object.fromEntries(field.names.map((name) => [name, valueIn(element, name)])), next = valuesOf(element), before = old && valuesOf(old);
    if (isNew) field.make(node, next);
    else changes.push(() => field.update(node, next, before));
    node.restore_ = () => field.update(node, next, next);
  }
  if (isNew) for (const name in mounts) if (valueIn(element, name)) layoutEffects.push(() => mounts[name](node, valueIn(element, name)));
  change("ref", (ref, before) => showRef(place, ref, before));
};

/* ---- Attributes ---- */

/** The attributes that aren't just written, each with one of the functions below. A module writes here those that it has. */
export const writers = {};

/** What is done for an attribute when its new element is in the page. */
export const mounts = {};

/** `autoFocus` */
export const focus = (node) => { if (/^(BUTTON|INPUT|SELECT|TEXTAREA)$/.test(node.nodeName)) node.focus(); };

/** `src` and `srcset`, once more for an image that was there before its listeners. */
export const load = (node, value) => { if (node.nodeName === "IMG") node.src = value; };
export const loadSet = (node, value) => { if (node.nodeName === "IMG" && !node.getAttribute("src")) node.srcset = value; };

/** For what isn't in the page at all. */
export const nothing = () => {};

// Whether a name is one of these, which are in one text. So a bundler can leave out what a page doesn't use, and that wouldn't be so for a list that is made with calls.
const isIn = (names, x) => ` ${names} `.includes(` ${x} `);

const isNothing = (value) => value == null || typeof value === "function" || typeof value === "symbol";
const isYes = (value) => !!value && !isNothing(value);
const isWritten = (value) => !isNothing(value) && typeof value !== "boolean";

const set = (node, name, value) => value === null ? node.removeAttribute(name) : node.setAttribute(name, value);

const write = (node, name, value, before) => {
  if (name[0] === "o" && name[1] === "n" && name.length > 2) {
    (node.listeners_ ||= {})[name] = value;
    // As in React: Safari on a phone doesn't tell the root of a click on an element that has no listener of its own.
    if (name === "onClick" && value) node.onclick = () => {};
  } else if (writers[name]) writers[name](node, name, value, before);
  else set(node, name, isNothing(value) || typeof value === "boolean" && !/^(data|aria)-/i.test(name) ? null : value);
};

/** `disabled`: it's there or not. */
export const flag = (node, name, value) => set(node, name, isYes(value) ? "" : null);

/** `draggable`: also `true` and `false` are written. */
export const said = (node, name, value) => set(node, name, isNothing(value) ? null : value);

/** `download`: a flag, or a text. */
export const flagOrText = (node, name, value) => set(node, name, value === true ? "" : isNothing(value) || value === false ? null : value);

/** `cols`: a number from 1. */
export const positive = (node, name, value) => set(node, name, !isNothing(value) && !isNaN(value) && value >= 1 ? value : null);

/** `rowspan`: a number. */
export const number = (node, name, value) => set(node, name, isNothing(value) || isNaN(value) ? null : value);

/** `muted`: no attribute, but a property of the element. */
export const property = (node, name, value) => { node[name] = value && isYes(value); };

/** `selected`, which is one only for an `<option>`. */
export const chosen = (node, name, value) => node.nodeName === "OPTION" ? property(node, name, value) : set(node, name, isWritten(value) ? value : null);

// As in React, a link runs no code.
const safe = (value) => /^[\u0000-\u001F ]*j[\r\n\t]*a[\r\n\t]*v[\r\n\t]*a[\r\n\t]*s[\r\n\t]*c[\r\n\t]*r[\r\n\t]*i[\r\n\t]*p[\r\n\t]*t[\r\n\t]*:/i.test("" + value)
  ? "javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')" : value;

/** `href`, `src`, `action`, and `data` of an `<object>` */
export const url = (node, name, value) => {
  const tag = node.nodeName.toLowerCase(), isUrl = name !== "data" || tag === "object", mayBeEmpty = name === "href" && tag === "a" || /action$/i.test(name) || !isUrl;
  set(node, name, isWritten(value) && (value !== "" || mayBeEmpty) ? isUrl ? safe(value) : value : null);
};

/** `xlink:href`, `xml:lang` */
export const spaced = (node, name, value) => {
  if (!isWritten(value)) node.removeAttribute(name);
  else node.setAttributeNS(name.startsWith("xml:") ? "http://www.w3.org/XML/1998/namespace" : "http://www.w3.org/1999/xlink", name, name === "xlink:href" ? safe(value) : value);
};

/** `dangerouslySetInnerHTML` */
export const html = (node, _, value, before) => { if (value?.__html != null && value.__html !== before?.__html) node.innerHTML = value.__html; };

// A number is one of pixels, but for these.
const unitless = "animationIterationCount aspectRatio borderImageOutset borderImageSlice borderImageWidth boxFlex boxFlexGroup boxOrdinalGroup columnCount columns flex flexGrow flexPositive flexShrink " +
  "flexNegative flexOrder gridArea gridRow gridRowEnd gridRowSpan gridRowStart gridColumn gridColumnEnd gridColumnSpan gridColumnStart fontWeight lineClamp lineHeight opacity order orphans scale " +
  "tabSize widows zIndex zoom fillOpacity floodOpacity stopOpacity strokeDasharray strokeDashoffset strokeMiterlimit strokeOpacity strokeWidth MozAnimationIterationCount MozBoxFlex " +
  "MozBoxFlexGroup MozLineClamp msAnimationIterationCount msFlex msZoom msFlexGrow msFlexNegative msFlexOrder msFlexPositive msFlexShrink msGridColumn msGridColumnSpan msGridRow msGridRowSpan " +
  "WebkitAnimationIterationCount WebkitBoxFlex WebKitBoxFlexGroup WebkitBoxOrdinalGroup WebkitColumnCount WebkitColumns WebkitFlex WebkitFlexGrow WebkitFlexPositive WebkitFlexShrink " +
  "WebkitLineClamp";

/** `style`. */
export const style = ({ style }, _, value, before) => {
  if (value != null && typeof value !== "object") throw error(62);
  const put = (name, value) => {
    const isNone = value == null || typeof value === "boolean" || value === "";
    if (name.startsWith("--")) style.setProperty(name, isNone ? "" : value);
    else style[name === "float" ? "cssFloat" : name] = isNone ? "" : typeof value === "number" && value !== 0 && !isIn(unitless, name) ? value + "px" : ("" + value).trim();
  };
  for (const name in before) if (!value || !Object.hasOwn(value, name)) put(name, "");
  for (const name in value) if (!before || before[name] !== value[name]) put(name, value[name]);
};

/** For a module with an `<svg>` or `<math>`: what is in one of them is made in another way. */
export const svg = () => {
  const spaces = { svg: "http://www.w3.org/2000/svg", math: "http://www.w3.org/1998/Math/MathML" };
  create = (tag, around) => {
    const isInside = Object.values(spaces).includes(around.namespaceURI) && around.tagName !== "foreignObject", space = isInside ? around.namespaceURI : spaces[tag];
    return space ? documentOf(around).createElementNS(space, tag) : documentOf(around).createElement(tag);
  };
};

/* ---- JSX of which little is known ---- */

// Attributes with a rule of their own, by the function that writes them.
const rules = [
  [flag, "allowFullScreen async autoPlay controls credentialless default defer disabled disablePictureInPicture disableRemotePlayback formNoValidate hidden inert itemScope loop noModule"],
  [flag, "noValidate open playsInline readOnly required reversed scoped seamless"],
  [said, "contentEditable draggable spellCheck value autoReverse externalResourcesRequired focusable preserveAlpha"],
  [flagOrText, "capture download"],
  [positive, "cols rows size span"],
  [number, "rowSpan start"],
  [property, "multiple muted"],
  [chosen, "selected"],
  [url, "href src action formAction data"],
  [style, "style"],
  [html, "dangerouslySetInnerHTML"],
  [spaced, "xlinkActuate xlinkArcrole xlinkHref xlinkRole xlinkShow xlinkTitle xlinkType xmlBase xmlLang xmlSpace"],
  [nothing, "autoFocus suppressContentEditableWarning suppressHydrationWarning defaultValue defaultChecked innerHTML innerText textContent"],
];

// Those that have hyphens in the page.
const hyphens = "acceptCharset httpEquiv accentHeight alignmentBaseline arabicForm baselineShift capHeight clipPath clipRule colorInterpolation colorInterpolationFilters colorProfile colorRendering " +
  "dominantBaseline enableBackground fillOpacity fillRule floodColor floodOpacity fontFamily fontSize fontSizeAdjust fontStretch fontStyle fontVariant fontWeight glyphName " +
  "glyphOrientationHorizontal glyphOrientationVertical horizAdvX horizOriginX imageRendering letterSpacing lightingColor markerEnd markerMid markerStart maskType overlinePosition " +
  "overlineThickness paintOrder pointerEvents renderingIntent shapeRendering stopColor stopOpacity strikethroughPosition strikethroughThickness strokeDasharray strokeDashoffset strokeLinecap " +
  "strokeLinejoin strokeMiterlimit strokeOpacity strokeWidth textAnchor textDecoration textRendering transformOrigin underlinePosition underlineThickness unicodeBidi unicodeRange unitsPerEm " +
  "vAlphabetic vHanging vIdeographic vMathematical vectorEffect vertAdvY vertOriginX vertOriginY wordSpacing writingMode xHeight";

const others = { className: "class", htmlFor: "for", tabIndex: "tabindex", crossOrigin: "crossorigin", xmlnsXlink: "xmlns:xlink" };

// The listeners for events that go up in the page, and for those that don't.
const goUp = "AuxClick Click ContextMenu Copy Cut Paste Drag DragEnd DragEnter DragExit DragLeave DragOver DragStart Drop Input KeyDown KeyUp MouseDown MouseMove MouseOut MouseOver MouseUp " +
  "PointerCancel PointerDown PointerMove PointerOut PointerOver PointerUp GotPointerCapture LostPointerCapture Reset Submit TouchCancel TouchEnd TouchMove TouchStart Wheel FullscreenChange " +
  "FullscreenError AnimationEnd AnimationIteration AnimationStart TransitionCancel TransitionEnd TransitionRun TransitionStart CompositionEnd CompositionStart CompositionUpdate";
const stay = "Abort BeforeToggle Cancel CanPlay CanPlayThrough Close DurationChange Emptied Encrypted Ended Error Invalid Load LoadedData LoadedMetadata LoadStart Pause Play Playing Progress RateChange " +
  "Resize Scroll ScrollEnd Seeked Seeking Stalled Suspend TimeUpdate Toggle VolumeChange Waiting";

// What can be the name of an attribute in React.
const start = ":A-Z_a-z\\u00C0-\\u00D6\\u00D8-\\u00F6\\u00F8-\\u02FF\\u0370-\\u037D\\u037F-\\u1FFF\\u200C-\\u200D\\u2070-\\u218F\\u2C00-\\u2FEF\\u3001-\\uD7FF\\uF900-\\uFDCF\\uFDF0-\\uFFFD";
const isName = /* @__PURE__ */ new RegExp(`^[${start}][${start}\\-.0-9\\u00B7\\u0300-\\u036F\\u203F-\\u2040]*$`);

const names = new Map();

// What a property of React is called here. What it needs beside that is set up, too.
const nameOf = (x) => {
  if (!names.has(x)) names.set(x, /^on./i.test(x) ? listenerOf(x) : attributeOf(x));
  return names.get(x);
};

const listenerOf = (x) => {
  const name = /PointerCapture$/.test(x) ? x : x.replace(/Capture$/, ""), what = name.slice(2), type = { DoubleClick: "dblclick", Focus: "focusin", Blur: "focusout" }[what];
  if (name === "onChange") forms();
  else if (/^on(Mouse|Pointer)(Enter|Leave)$/.test(name)) hover();
  else if (/^on(Select|BeforeInput|KeyPress)$/.test(name)) throw new Error(`${name} needs React`);
  else if (type || name.startsWith("on") && isIn(goUp, what)) events[type || what.toLowerCase()] = name;
  else if (name.startsWith("on") && isIn(stay, what)) alone(what.toLowerCase(), name);
  return x;
};

const attributeOf = (x) => {
  const rule = isName.test(x) ? rules.find(([, names]) => isIn(names, x))?.[0] : nothing;
  const name = rule === spaced ? x.replace(/[A-Z]/, (c) => ":" + c.toLowerCase()) : isIn(hyphens, x) ? x.replace(/[A-Z]/g, (c) => "-" + c.toLowerCase()) : others[x] || x;
  if (rule) writers[name] = rule;
  if (x === "autoFocus") mounts[name] = focus;
  if (x === "src") mounts[name] = load;
  if (x === "srcSet") mounts[name] = loadSet;
  return name;
};

/** JSX as React has it, for a type or properties that nobody knows before the page runs. */
export const jsx = (type, properties, key) => {
  if (typeof type !== "string") return spread(type, properties, key);
  const { children, key: own = key, ...rest } = properties, names = {}, values = [children], isFunction = (x) => typeof rest[x] === "function";
  if (/^(title|meta|link|script|html|head|body|noscript)$|-/.test(type) || rest.is || isFunction("action") || isFunction("formAction")) throw new Error(`<${type}> needs React here`);
  if (/^(input|textarea|select)$/.test(type)) forms();
  if (/^(svg|math)$/.test(type)) svg();
  keepsFocus();
  const all = Object.keys(rest);
  // an image gets its source last
  if (type === "img") all.sort((a, b) => ["srcSet", "src"].indexOf(a) - ["srcSet", "src"].indexOf(b));
  for (const x of all) names[nameOf(x)] = values.push(rest[x]) - 1;
  return element([type, names, [0]], values, own);
};

/* ---- The fields of a form ---- */

const textOf = (value) => "" + (isNothing(value) ? "" : value);
const isCheckable = (node) => /^(checkbox|radio)$/.test(node.type);

// What the field had when the program saw it last. What the program writes is known, so the rest is what the user did.
const track = (node) => {
  const name = isCheckable(node) ? "checked" : "value", own = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(node), name);
  node.last_ = "" + node[name];
  if (own?.set) Object.defineProperty(node, name, {
    configurable: true,
    enumerable: true,
    get() { return own.get.call(this); },
    set(value) {
      node.last_ = "" + value;
      own.set.call(this, value);
    },
  });
};

const hasChangedValue = (node) => {
  const value = "" + (isCheckable(node) ? node.checked : node.value), isOther = value !== node.last_;
  node.last_ = value;
  return isOther;
};

const choose = (node, isMultiple, value, isDefault) => {
  const options = [...node.options];
  if (isMultiple) options.forEach((option) => {
    const isChosen = [...value].some((x) => "" + x === option.value);
    if (option.selected !== isChosen) option.selected = isChosen;
    if (isChosen && isDefault) option.defaultSelected = true;
  });
  else {
    const chosen = options.find((option) => option.value === textOf(value)), shown = chosen || options.find((option) => !option.disabled);
    if (shown) shown.selected = true;
    if (chosen && isDefault) chosen.defaultSelected = true;
  }
};

const input = {
  names: ["type", "name", "value", "defaultValue", "checked", "defaultChecked"],
  make(node, { type, name, value, defaultValue, checked, defaultChecked }) {
    if (isWritten(type)) node.type = type;
    if (value != null || defaultValue != null) {
      if (value == null && (type === "submit" || type === "reset")) return track(node);
      const text = textOf(value ?? defaultValue);
      if (text !== node.value) node.value = text;
      node.defaultValue = text;
    }
    const isOn = isYes(checked ?? defaultChecked);
    node.checked = isOn;
    node.defaultChecked = isOn;
    if (isWritten(name)) node.name = name;
    track(node);
  },
  update(node, { type, name, value, defaultValue, checked, defaultChecked }, before) {
    // without a name for a moment, so that no other radio button goes off
    node.name = "";
    if (isWritten(type)) node.type = type;
    else node.removeAttribute("type");
    const keep = (value) => { if (node.defaultValue !== "" + value) node.defaultValue = "" + value; };
    if (value != null) {
      const text = textOf(value);
      // 1.0 stays as the user wrote it when the value is 1
      if (type === "number" ? value === 0 && node.value === "" || node.value != value : node.value !== text) node.value = text;
      keep(type === "number" && node.value == value ? node.value : text);
    } else {
      if (type === "submit" || type === "reset") node.removeAttribute("value");
      if (defaultValue != null) keep(textOf(defaultValue));
      else if (before.defaultValue != null) node.removeAttribute("value");
    }
    if (checked != null) node.checked = isYes(checked);
    else if (defaultChecked != null) node.defaultChecked = !!defaultChecked;
    if (isWritten(name)) node.name = "" + name;
    else node.removeAttribute("name");
  },
};

const textarea = {
  names: ["value", "defaultValue"],
  make(node, { value, defaultValue }) {
    const given = value ?? defaultValue;
    node.defaultValue = textOf(given);
    if (given && node.textContent === given) node.value = given;
    track(node);
  },
  update(node, { value, defaultValue }) {
    const text = textOf(value);
    if (value != null && node.value !== text) node.value = text;
    if (value == null || defaultValue != null) node.defaultValue = textOf(defaultValue);
    else if (node.defaultValue !== text) node.defaultValue = text;
  },
};

const select = {
  names: ["multiple", "value", "defaultValue"],
  // before its options come, since it chooses one of them by itself
  begin(node, get) {
    if (get("multiple")) node.multiple = true;
    else if (get("size")) node.size = get("size");
  },
  make(node, { multiple, value, defaultValue }) {
    node.multiple = !!multiple;
    if (value != null) choose(node, !!multiple, value);
    else if (defaultValue != null) choose(node, !!multiple, defaultValue, true);
  },
  update(node, { multiple, value, defaultValue }, before) {
    if (multiple !== before.multiple) node.multiple = isYes(multiple);
    if (value != null) choose(node, !!multiple, value);
    else if (!multiple !== !before.multiple) choose(node, !!multiple, defaultValue ?? (multiple ? [] : ""), defaultValue != null);
  },
};

// Whether an event of this type is a `change` in the sense of React.
const isChange = (type, node) => {
  if (!node.restore_) return false;
  if (node.nodeName === "SELECT" || node.type === "file") return type === "change";
  const isOne = isCheckable(node) ? type === "click"
    : /^(input|change)$/.test(type) && /^(textarea|color|date|datetime-local|email|month|number|password|range|search|tel|text|time|url|week)$/.test(node.type);
  return isOne && hasChangedValue(node);
};

// A field has the value that its component says, also when that didn't follow what the user did.
const restore = (node) => {
  node.restore_();
  if (node.type !== "radio" || !node.name) return;
  const all = [...node.getRootNode().querySelectorAll("input[type=radio]")].filter((other) => other.name === node.name && other.form === node.form);
  for (const other of all) if (other !== node) other.restore_?.();
  all.forEach(hasChangedValue);
};

// The fields that have changed in the event of now.
let changed = [];

/** For a module with fields: `onChange`, and values that the component decides on. */
export const forms = () => {
  Object.assign(fields, { input, textarea, select });
  for (const type of ["click", "input", "change"]) events[type] ||= "";
  more.forms = (tell, { type }, path) => {
    const [target] = path;
    if (!target || !isChange(type, target)) return;
    changed.push(target);
    // the way down and the way up are one here
    tell({ type: "change", target }, [...listenersOf([...path].reverse(), "onChangeCapture"), ...listenersOf(path, "onChange")]);
  };
  more.after = () => {
    if (!changed.length) return;
    flush();
    const all = changed;
    changed = [];
    all.forEach(restore);
  };
};

const showRef = (place, ref, before) => {
  if (before) changes.push(() => place.onRemove());
  if (ref) layoutEffects.push(() => {
    const isFunction = typeof ref === "function";
    let detach;
    place.onRemove = () => safely(() => typeof detach === "function" ? detach() : isFunction ? ref(null) : ref.current = null);
    if (isFunction) detach = ref(place.node);
    else ref.current = place.node;
  });
  else changes.push(() => { place.onRemove = null; });
};

// All that is shown within an element, a component or a fragment. React looks for a single child by its key alone, and not by where it was.
const showChildren = (place, value, isNew) => {
  if (value && value.type === Fragment && value.key === null) value = value.values.children;
  const kind = kindOf(value);
  if (kind === List && !value.type) showList(place, [...value], isNew);
  else showList(place, [value], isNew, (key) => kind === Text ? place.places[0] : place.places.find((inner) => inner.key === key));
};

const showList = (place, values, isNew, find) => {
  const old = place.places, next = [], kept = [];
  if (!find) {
    const byKey = new Map(old.map((inner) => [inner.key ?? inner.at, inner]));
    find = (key, at) => byKey.get(key ?? at);
  }
  let last = -1;
  values.forEach((value, at) => {
    const kind = kindOf(value);
    if (!kind) return;
    const key = value.key ?? null;
    let inner = find(key, at);
    if (inner?.kind === kind) {
      kept[inner.index] = true;
      if (inner.at < last) inner.isPlaced = false;
      else last = inner.at;
    } else inner = { up: place, key, kind, places: [], isPlaced: !!isNew };
    inner.at = at;
    next.push(inner);
  });
  const gone = old.filter((inner) => !kept[inner.index]);
  if (gone.length) hasRemoved = true;
  next.forEach((inner, i) => { inner.index = i; });
  if (isNew) place.places = next;
  else changes.push(() => {
    place.places = next;
    gone.forEach((inner) => remove(inner, hostOf(place).node));
  });
  next.forEach((inner) => show(inner, values[inner.at], isNew || !("value" in inner)));
};

/* ---- Components ---- */

// The component that runs, the hook that it has come to, its effects that have to run, and whether it got something new.
let now = null, hookIndex, due, hasChanged;

const run = (place, hasNewProperties, isNew) => {
  const { kind, value: { values }, isWaiting } = place;
  let value, count = 0;
  place.hooks ||= [];
  hasChanged = hasNewProperties || place.hasNewContext;
  place.hasNewContext = false;
  // again, when it has set a state of its own
  do {
    if (count++ > 25) throw error(301);
    place.isWaiting = false;
    now = place;
    hookIndex = 0;
    due = [];
    value = (kind.type || kind)(values);
  } while (place.isWaiting);
  const effects = due;
  now = null;
  if (!hasChanged) return visit(place);
  place.isStale = isWaiting;
  place.isBelow = false;
  showChildren(place, value, isNew);
  put(place);
  if (effects.length) commit(effects.map((take) => take()));
};

// What is the same as before is left alone, but for the components in it that have to run.
const visit = (place) => {
  place.isStale = false;
  if (place.isWaiting) return run(place);
  if (place.isBelow) {
    place.isBelow = false;
    place.places.forEach(visit);
  }
};

const hook = (make) => now.hooks[hookIndex++] ||= make(now);

const stateOf = (initial, reducer, isEager) => {
  const state = hook((place) => ({
    value: initial(),
    updates: [],
    set: (next) => {
      if (place !== now) {
        // What changes nothing makes nothing run, but for the first time after another update (`isStale`).
        if (isEager && !place.isWaiting && !place.isStale) try {
          const value = reducer(state.value, next);
          if (Object.is(value, state.value)) return;
          next = () => value;
        } catch {} // it throws again when the component runs
        wait(place);
      }
      state.updates.push(next);
      place.isWaiting = true;
    },
  }));
  const { updates } = state;
  state.updates = [];
  for (const next of updates) {
    const value = reducer(state.value, next);
    hasChanged ||= !Object.is(value, state.value);
    state.value = value;
  }
  return [state.value, state.set];
};

export const useState = (initial) => stateOf(() => typeof initial === "function" ? initial() : initial, (value, next) => typeof next === "function" ? next(value) : next, true);

export const useReducer = (reducer, initial, init) => stateOf(() => init ? init(initial) : initial, reducer);

export const useRef = (initial) => hook(() => ({ current: initial }));

const isSameList = (a, b) => !!a && !!b && a.every((x, i) => Object.is(x, b[i]));

export const useMemo = (make, needs) => {
  const memo = hook(() => ({}));
  if (!isSameList(memo.needs, needs)) {
    memo.value = make();
    memo.needs = needs;
  }
  return memo.value;
};

export const useCallback = (f, needs) => useMemo(() => f, needs);

/** What remembered blocks keep (`c` of `react/compiler-runtime`). What no block has written yet is no value that a program has. */
export const c = (size) => hook(() => Array(size).fill(Symbol.for("react.memo_cache_sentinel")));

/* ---- Context and memo ---- */

export const createContext = (initial) => {
  const context = {
    initial,
    show(place, { values: { value } }, old) { if (old && !Object.is(old.values.value, value)) place.places.forEach((inner) => tell(inner, context)); },
    Consumer: ({ children }) => children(useContext(context)),
  };
  context.Provider = context;
  return context;
};

export const useContext = (context) => {
  let place = now;
  if (!place.contexts?.includes(context)) (place.contexts ||= []).push(context);
  do place = place.up; while (place && place.kind !== context);
  return place ? place.value.values.value : context.initial;
};

// The components in a place that use a context have to run, but for those that get it from somewhere nearer.
const tell = (place, context) => {
  if (place.kind === context) return false;
  let isUsed = false;
  if (place.contexts?.includes(context)) isUsed = place.isWaiting = place.hasNewContext = true;
  for (const inner of place.places) isUsed = tell(inner, context) || isUsed;
  place.isBelow ||= isUsed;
  return isUsed;
};

const isShallowSame = (a, b) => {
  const names = Object.keys(a);
  return names.length === Object.keys(b).length && names.every((name) => Object.hasOwn(b, name) && Object.is(a[name], b[name]));
};

export const memo = (type, isSame = isShallowSame) => ({ type, isSame });

/* ---- Effects ---- */

// Those of `useEffect` that are still to come: what ends first, and then what begins.
let ending = [], beginning = [];

// 0 is `useInsertionEffect`, 1 is `useLayoutEffect`, and 2 is `useEffect`.
const effectOf = (phase) => (create, needs) => {
  const effect = hook(() => ({ phase }));
  now.onRemove = removeEffects;
  // `needs` are those with which it has run. A component can run more than once before that.
  if (!isSameList(effect.needs, needs)) due.push(() => {
    effect.create = create;
    effect.needs = needs;
    return effect;
  });
};

export const useInsertionEffect = effectOf(0);
export const useLayoutEffect = effectOf(1);
export const useEffect = effectOf(2);

const end = (effect) => () => {
  const { cleanup } = effect;
  effect.cleanup = undefined;
  if (cleanup) cleanup();
};

const begin = (effect) => {
  const { create } = effect;
  effect.cleanup = create();
};

// The effects of a component, when all that it shows is in the page.
const commit = (effects) => {
  const of = (phase) => effects.filter((effect) => effect.phase === phase), ends = (phase) => of(phase).map(end);
  changes.push(...ends(0), () => of(0).forEach(begin), ...ends(1), () => ending.push(...ends(2)));
  layoutEffects.push(() => of(1).forEach(begin));
  beginning.push(() => of(2).forEach(begin));
};

const removeEffects = ({ hooks }) => [0, 1, 2].forEach((phase) => hooks.forEach((hook) => {
  if (hook.phase === phase) phase < 2 ? safely(end(hook)) : ending.push(end(hook));
}));

/* ---- When something happens ---- */

// A state that is set in a layout effect, or in one of these events, is shown before anything else happens. Otherwise that's a task of its own, and so are the effects.
const urgent = /^(before(toggle|blur|input)|afterblur|cancel|(aux|dbl)?click|close|contextmenu|copy|cut|paste|drag(end|start)|drop|focus(in|out)?|blur|input|invalid|key(down|press|up)|(mouse|pointer)(down|up)|pointercancel|pause|play|ratechange|reset|seeked|submit|toggle|touch(cancel|end|start)|(volume|selection|hash|fullscreen)?change|fullscreenerror|textInput|composition(start|end|update)|popstate|select(start)?)$/;

// `isUrgent` says it for what is set now, and nothing when that depends on the event.
let roots = [], root, isUrgent, isScheduled = false, isBusy = false, isQuiet = false, isInEvent = false, nested = -1;

// What waits is done in a task of its own, but for what comes after a change of the page. That waits for the next one, so that the browser can show the page before. `isShown` says that
// nothing has changed since.
const channel = new MessageChannel(), tasks = [];
let hasTask = false, isShown;
const post = () => {
  hasTask = true;
  channel.port2.postMessage(null);
};
channel.port1.onmessage = () => {
  isShown = true;
  while (tasks.length && isShown) tasks.shift()();
  hasTask = false;
  if (tasks.length) post();
};
const later = (task) => {
  tasks.push(task);
  if (!hasTask) post();
};

// A component has to run again. One that isn't in the page any more has no root.
const wait = (place) => {
  if (nested > 50) throw error(185);
  while (place.up) {
    place = place.up;
    place.isBelow = true;
  }
  if (place.errors) schedule(place, isUrgent ?? urgent.test(window.event?.type));
};

const schedule = (root, isUrgent) => {
  root.isWaiting = true;
  root.isUrgent ||= isUrgent;
  if (!roots.includes(root)) roots.push(root);
  if (!isScheduled) queueMicrotask(() => {
    isScheduled = false;
    for (const root of roots) if (!root.isUrgent && !root.hasTask) {
      root.hasTask = true;
      later(() => {
        root.hasTask = false;
        flush(() => update(root));
      });
    }
    flush();
  });
  isScheduled = true;
};

// An error that no component catches. As in React, nothing of the root stays in the page, and the error is reported.
const safely = (f) => {
  try { f(); } catch (error) {
    root.errors.push(error);
    root.next = null;
    schedule(root, true);
  }
};

const perform = (isUrgentNow, list) => {
  isUrgent = isUrgentNow;
  list.forEach(safely);
  isUrgent = undefined;
};

/** For a module with something that can have the focus. What is moved in the page loses it. As in React, it gets it back, and no listener hears of that. */
export const keepsFocus = () => { more.focus = keepFocus; };

const keepFocus = () => {
  const document = documentOf(root.node), field = document.activeElement, isText = /^(text|search|tel|url|password|textarea)$/.test(field?.type), { selectionStart, selectionEnd } = isText ? field : {};
  return () => {
    if (!field || document.activeElement === field || !field.isConnected) return;
    if (isText) field.setSelectionRange(selectionStart, selectionEnd);
    const scrolled = [];
    for (let at = field; at = at.parentElement;) scrolled.push([at, at.scrollLeft, at.scrollTop]);
    field.focus();
    for (const [at, left, top] of scrolled) Object.assign(at, { scrollLeft: left, scrollTop: top });
  };
};

const settle = () => {
  const list = [...ending, ...beginning];
  ending = [];
  beginning = [];
  perform(false, list);
};

// Does this, and then all that is urgent, until nothing is. What is set in an effect waits until all effects are through.
const flush = (first) => {
  if (isBusy) return;
  isBusy = true;
  first?.();
  let next;
  while (next = roots.find((root) => root.isUrgent)) update(next);
  nested = -1;
  isBusy = false;
};

const update = (next) => {
  settle();
  root = next;
  if (!root.isWaiting) return;
  const { errors, isUrgent } = root, isFirst = !root.places.length;
  root.errors = [];
  root.isWaiting = root.isUrgent = false;
  roots = roots.filter((other) => other !== root);
  try {
    if ("next" in root) showChildren(root, root.next);
    else visit(root);
  } catch (error) {
    errors.push(error);
    now = null;
    changes = [];
    layoutEffects = [];
    beginning = [];
    showList(root, []);
  }
  delete root.next;
  const first = changes, then = layoutEffects;
  changes = [];
  layoutEffects = [];
  listenTo(root); // a module that came later can have brought other events
  if (beginning.length || hasRemoved) later(() => flush(settle));
  hasRemoved = false;
  if (isFirst) clear(root.node);
  const giveBack = more.focus?.();
  isQuiet = true;
  perform(true, first);
  giveBack?.();
  isQuiet = false;
  perform(true, then);
  isShown = false;
  errors.forEach((error) => reportError(error));
  if (isUrgent) settle();
  nested++;
};

/* ---- The root ---- */

/** The events for which a template has a listener: `click` is `onClick`. */
export const events = {};

// What `forms`, `hover` and `keepsFocus` bring: more listeners for an event on its way up, what is done when all of them are through, and what is done before the page changes.
const more = {};

// The elements from here up to the root.
const pathOf = (root, node) => {
  let path = [];
  for (; node && node !== root.node; node = node.parentNode) {
    // what is in a root within this one has run its listeners there
    if (node.isRoot_) path = [];
    path.push(node);
  }
  return path;
};

const listenersOf = (path, name) => path.filter((node) => node.listeners_?.[name] != null &&
  // a button that is off gets nothing of the mouse
  !(node.disabled && /^(BUTTON|INPUT|SELECT|TEXTAREA)$/.test(node.nodeName) && /^on(Click|DoubleClick|Mouse(Down|Move|Up|Enter))/.test(name))).map((node) => [node, node.listeners_[name]]);

// A listener gets the event of the browser with what React has changed in it. That's another object, so that nobody else sees this.
const dispatch = (event, own, listeners) => {
  let isStopped = false;
  const all = {
    nativeEvent: event,
    currentTarget: null,
    defaultPrevented: event.defaultPrevented,
    persist() {},
    isPersistent: () => true,
    isDefaultPrevented: () => all.defaultPrevented,
    isPropagationStopped: () => isStopped,
    preventDefault() {
      all.defaultPrevented = true;
      event.preventDefault();
    },
    stopPropagation() {
      isStopped = true;
      event.stopPropagation();
    },
    ...own,
  };
  const given = new Proxy(event, {
    get(_, name) {
      if (Object.hasOwn(all, name)) return all[name];
      const value = event[name];
      return typeof value === "function" ? value.bind(event) : value;
    },
    set: (_, name, value) => Reflect.set(all, name, value),
  });
  for (const [node, listener] of listeners) if (!isStopped) {
    all.currentTarget = node;
    try { listener(given); } catch (error) { reportError(error); }
    all.currentTarget = null;
  }
};

const ways = {};

/** For a module with `onLoad` and the like. In the browser these events don't go up from their element. In React they do, all but `scroll`. So the root hears of them on their way down. */
export const alone = (type, name) => {
  events[type] = name;
  ways[type] = (path, target) => {
    const tag = target.nodeName.toLowerCase();
    if (path[0] !== target) return [];
    if (/^scroll/.test(type)) return [target];
    const isOne = /toggle$/.test(type) ? tag === "dialog" || target.hasAttribute("popover") || tag === "details" && type === "toggle" : type === "cancel" || type === "close" ? tag === "dialog"
      : type === "invalid" ? /^(input|select|textarea)$/.test(tag) : type === "load" ? /^(iframe|object|img|image|embed|source|link)$/.test(tag)
      : type === "error" ? /^(video|audio|img|image|embed|source|link)$/.test(tag) : /^(video|audio)$/.test(tag);
    return isOne ? path : [];
  };
};

/** For a module with `onMouseEnter` and the like. An element is entered when the mouse comes from outside of it, and not from one within it. */
export const hover = () => {
  for (const kind of ["mouse", "pointer"]) for (const way of ["out", "over"]) events[kind + way] ||= "";
  more.hover = (tell, event, _, root) => {
    const [, kind, way] = /^(mouse|pointer)(out|over)$/.exec(event.type) || [], { relatedTarget: other, target } = event, isInside = (node) => !!node && root.node.contains(node);
    // the one that came before this has told of it
    if (!kind || way === "over" && isInside(other)) return;
    const [from, to] = [way === "out" && target, way === "out" ? other : target].map((node) => isInside(node) && node !== root.node ? node : null);
    const left = pathOf(root, from), entered = pathOf(root, to), Kind = kind === "mouse" ? "Mouse" : "Pointer";
    const view = target.ownerDocument.defaultView, ends = [from || view, to || view];
    tell({ type: kind + "leave", target: ends[0], relatedTarget: ends[1] }, listenersOf(left.filter((node) => !entered.includes(node)), `on${Kind}Leave`));
    tell({ type: kind + "enter", target: ends[1], relatedTarget: ends[0] }, listenersOf(entered.filter((node) => !left.includes(node)).reverse(), `on${Kind}Enter`));
  };
};

// An event goes up to the root, and its listeners run there: first those for the way down, and then those for the way up.
const listen = (root, type, isDown) => root.node.addEventListener(type, (event) => {
  if (isQuiet) return;
  const target = event.target.nodeType === 3 ? event.target.parentNode : event.target, path = pathOf(root, target), name = events[type], isOuter = !isInEvent, all = [];
  const tell = (own, listeners) => { if (listeners.length) all.push([own, listeners]); };
  const own = { type: { focusin: "focus", focusout: "blur" }[type] || type, target };
  // who hears of it is clear before the first one does
  if (isDown) {
    tell(own, listenersOf([...path].reverse(), name + "Capture"));
    if (ways[type]) tell(own, listenersOf(ways[type](path, target), name));
  } else {
    if (type !== "click" || event.button !== 2) tell(own, listenersOf(path, name));
    more.hover?.(tell, event, path, root);
    more.forms?.(tell, event, path);
  }
  isInEvent = true;
  for (const [own, listeners] of all) dispatch(event, own, listeners);
  if (!isOuter) return;
  isInEvent = false;
  more.after?.();
}, /^(touch(start|move)|wheel)$/.test(type) ? { capture: isDown, passive: true } : isDown);

const listenTo = (root) => {
  for (const type in events) if (!root.listens[type]) {
    root.listens[type] = true;
    listen(root, type, true);
    if (!ways[type]) listen(root, type, false);
  }
};

// What was in the page before. In the body scripts and styles stay.
const clear = (node) => {
  if (/^(HTML|HEAD|BODY)$/.test(node.nodeName)) [...node.childNodes].forEach((child) => {
    if (!/^(SCRIPT|STYLE)$/.test(child.nodeName) && !(child.nodeName === "LINK" && child.rel.toLowerCase() === "stylesheet")) child.remove();
  });
  else node.textContent = "";
};

/** `createRoot` of `react-dom/client`. */
export const createRoot = (node) => {
  const root = { node, places: [], errors: [], listens: {}, isPlaced: true };
  node.isRoot_ = true;
  listenTo(root);
  const render = (next, isUrgent) => {
    root.next = next;
    schedule(root, isUrgent);
  };
  return {
    render: (next) => render(next, isUrgent ?? urgent.test(window.event?.type)),
    unmount() {
      render(null, true);
      flush();
    },
  };
};
