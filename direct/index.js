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
    if (isNew) place.node = document.createTextNode(value);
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

const valueIn = ([, properties], values, name) => typeof properties[name] === "number" ? values[properties[name]] : properties[name];

const showElement = (place, { type, values }, old, isNew) => {
  const [tag, properties, children] = type, node = place.node ||= document.createElement(tag);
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
    const value = valueIn(type, values, name), before = old && valueIn(old.type, old.values, name);
    if (!Object.is(value, before)) use(value, before);
  };
  change("ref", (ref, before) => showRef(place, ref, before));
  for (const name in { ...properties, ...old?.type[1] }) if (name !== "ref") change(name, (value) => isNew ? write(node, name, value) : changes.push(() => write(node, name, value)));
};

const write = (node, name, value) => {
  if (name[0] === "o" && name[1] === "n") {
    (node.listeners_ ||= {})[name] = value;
    // As in React: Safari on a phone doesn't tell the root of a click on an element that has no listener of its own.
    if (name === "onClick" && value) node.onclick = () => {};
  } else if (value == null || typeof value === "function" || typeof value === "symbol" || typeof value === "boolean" && !/^(data|aria)-/.test(name)) node.removeAttribute(name);
  else node.setAttribute(name, value);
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
let roots = [], root, isUrgent, isScheduled = false, isBusy = false, nested = -1;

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
  perform(true, first);
  perform(true, then);
  isShown = false;
  errors.forEach((error) => reportError(error));
  if (isUrgent) settle();
  nested++;
};

/* ---- The root ---- */

/** The events for which a template has a listener: `click` is `onClick`. */
export const events = {};

// An event goes up to the root, and its listeners run there, as in React: first those for the way down, and then those for the way up.
const listen = (root, type, isDown) => root.node.addEventListener(type, (event) => {
  if (type === "click" && event.button === 2) return;
  const name = events[type] + (isDown ? "Capture" : ""), found = [];
  for (let at = event.target; at && at !== root.node; at = at.parentNode) {
    // what is in a root within this one has run its listeners there
    if (at.isRoot_) found.length = 0;
    const listener = at.listeners_?.[name];
    if (listener) found.push([at, listener]);
  }
  if (isDown) found.reverse();
  Object.assign(event, { nativeEvent: event, persist() {}, isDefaultPrevented: () => event.defaultPrevented, isPropagationStopped: () => event.cancelBubble });
  for (const [at, listener] of found) if (!event.cancelBubble) {
    Object.defineProperty(event, "currentTarget", { value: at, configurable: true });
    try { listener(event); } catch (error) { reportError(error); }
  }
  delete event.currentTarget;
}, isDown);

const listenTo = (root) => {
  for (const type in events) if (!root.listens[type]) {
    root.listens[type] = true;
    listen(root, type, true);
    listen(root, type, false);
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
