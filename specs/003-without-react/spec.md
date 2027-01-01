**ID**: `003-without-react` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002, lean-web-facts spec 027, spec 028

# Without React

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Jan 1 2027: "Can we do something like svelte where we take react code and replace the code with pure mutations and remove react runtime altogether?" And of what makes that hard: "Can we start writing facts and proofs for all these?"

A component says what the page looks like. React compares that with what it said before, and changes the page. The blocks of spec 002 say already which part of a component depends on which values. So a compiler can write code that makes each element once and runs, after a change of state, only the parts that depend on it. Then no React is on the page.

Whether such a page shows the same is no question of trust. The check of spec 001 FR11 takes the app with the real React DOM on one side, and the new code on the other. It knows neither React nor this compiler.

## Terms

- **Direct code**: code that changes the document itself, without an element tree and without a comparison.
- **Root**: what a call of `createRoot` renders.
- **Place**: where an element stands in what a component returns, with the keys of the lists around it. React keeps an element as long as its place and its type are the same.

## Requirements

- **FR1 — The page decides.** The input is a page with the real React DOM in it, and the output is a page. The output MUST show the same as the input, whatever the visitor does, whatever comes from outside and in whichever order: that is the theorem of the check, and nothing about React is a hypothesis of it. Where the check doesn't say yes, the page MUST keep React.
- **FR2 — A root as a whole.** When one component of a root can't be converted, the whole root MUST keep React, and the compiler MUST say which component it was and why. React is left out of a page when no root needs it.
- **FR3 — Elements.** An element MUST be made once for each place, be kept while its type is the same, be made anew for another type, and be moved with its key. Attributes, properties, styles and listeners MUST be set as React DOM sets them: `className`, `htmlFor`, `style`, `value`, `checked`, `null` and booleans among them.
- **FR4 — State.** `useState` and `useReducer` become variables. Updates MUST be done where React does them: after all listeners of an event that run on its way down, and again after those that run on its way up, each function with what the one before it gave, and none when the state is the same by `Object.is`.
- **FR5 — What is computed.** `useMemo`, `useCallback`, `useContext`, `memo`, `useId` and hooks that people write MUST become plain code that runs when something that it depends on has changed.
- **FR6 — Effects and refs.** What runs before the page is shown and what runs after it, each cleanup, and each ref MUST come in React's order, children before parents.
- **FR7 — Lists of any length.** A list that grows with each click or comes from a server has no greatest length. The check MUST say yes for all lengths at once (lean-web-facts spec 028), and the direct code MUST change only the items that have changed.
- **FR8 — Waiting.** `Suspense`, `lazy`, `use` and transitions depend on what comes first: an answer, a click, a timer. The output MUST show the same in every order that can happen (lean-web-facts spec 027). Where React is free to choose, as when it goes on with a transition, one of its choices is enough.
- **FR9 — Errors.** Error boundaries and class components MUST be converted or keep the root on React. An exception that nobody catches MUST be reported as it was.
- **FR10 — Libraries.** A library is JavaScript like the app, and MUST be compiled together with it. None MAY need a case of its own in the compiler.
- **FR11 — Measured.** For each app in `tests/page`, and for one real app: how many components are converted, the bytes of the page, and the steps of the machine for loading and for each event, with and without React.

## How it's done

`lake exe react-compiler --direct in.js -o out.js` (`def ReactCompiler.Direct.compileText`) compiles a module as always, with the blocks that it remembers, and then changes only its JSX. The JavaScript of a component stays.

**Templates.** A piece of JSX becomes a template, which is there once for the module, and its values. `<p title={name}>Hi {name}, <b>{n}</b></p>` is `element(t, [name, name, n])` with

```js
const t = ["p", { title: 0 }, ["Hi ", 1, ", ", ["b", {}, [2]]]];
```

A number stands for the value with this number, a text for itself, and an array for an element in this one. Where the same template is shown again, only the values that have changed are written. Another template or another key makes new elements. So conditions, lists, `children` and elements that are kept in variables are all one case, and nobody has to find out where an element goes. A block that is skipped gives the same value as before, and then that part of the page isn't even looked at.

**What the page needs beside that** is in `direct/index.js`: 8.7 KB when it's minified, and up to 21 KB for a page that uses all of it. It runs a component again when its state, a context or its properties have changed, writes what has changed, and does all of it in the order of React.

**Attributes and events.** React DOM writes some attributes in a way of their own: `disabled` is there or not, `0` in a `style` has no unit and `4` has, a link runs no code. There is a function for each of these ways, and a module brings only those that it needs: `_writers.disabled = _flag`. The fields of a form, `<svg>`, and events like `onMouseEnter`, which React DOM makes out of others, come in the same way. Where the properties aren't written out (`{...props}`), or nobody knows what the type is (`const Tag = isLink ? "a" : Row`), all of that comes along, and the page finds out what it needs.

**What isn't done yet**, in the order in which it comes. An app that uses one of these keeps React, and the compiler says which one it is and in which function (`def ReactCompiler.Direct.whyNot`).

1. Apps of more than one module, with the components, hooks and contexts of libraries.
2. Error boundaries and classes, `useId`, `forwardRef`, `useImperativeHandle`, `useSyncExternalStore`, portals, `cloneElement`.
3. `Suspense`, `lazy`, `use`, transitions, and forms with a function as their `action`.
4. `<title>`, `<meta>` and the others that go to the head of the page, elements with `is` or a hyphen in the name, `onSelect`, `onBeforeInput` and `onKeyPress`.

Of the 740 components in React Compiler's own test inputs, 501 need no React today. 223 more need it only for something of another module, which is nearly always the one that those tests share. 16 need it for the rest of this list (`lake exe react-compiler-check direct <directory>`).

**It can do something else than React in two cases**, and then the check of the page says no:

- A rule of React is broken: a hook in a condition, two children with the same key, an object as a child. React has an error for some of these.
- An event sets a state to what it is, and then something that is no event sets it to something else. React does the next update in two steps, and its effects don't wait until the page is shown.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lake exe facts-check same --page button` of lean-web-facts says yes for `tea.jsx` and `hooks.jsx` with the real React DOM on one side and the output of `--direct` on the other (`tests/page/build.js` makes the pages, DEC-3); TODO the check as a part of the compiler, and a page that keeps React when it says no | proof, conformance |
| FR2 | `def ReactCompiler.Direct.whyNot` says what a module needs React for, and then `--direct` writes nothing; `lake exe react-compiler-check direct <directory>` counts that; TODO a page with two roots, one of which keeps React | conformance |
| FR3 | `node tests/page/attributes.js` gives every attribute that React DOM knows, on 17 elements, 18 kinds of values, with React DOM and without, in Chromium; `node tests/page/fields.js` gives the fields of a form, styles, links and the focus the same keys and clicks in both, and compares the document, the fields, the selection and what the listeners say; with `wrong` the first one puts 6 mistakes into `direct/index.js` and the second one 10, and each is found | conformance |
| FR3 to FR6, FR9 | `node tests/page/random.js 0 10000` plays apps that are made by chance with React DOM and without, and compares what the page shows, which nodes are still the same, and in which order effects, listeners and refs run, also when something is thrown in one of them; `node tests/page/random.js wrong` puts 15 mistakes into `direct/index.js`, and each is found; TODO what isn't done yet | conformance |
| FR7 | lists are in `random.js`; TODO an app whose list grows with each click, for the check | conformance |
| FR8 | TODO | conformance |
| FR10 | DEC-2; TODO an app with two libraries | conformance |
| FR11 | DEC-1, DEC-3; TODO one real app | integration |

## Decision log

### DEC-3 — The JavaScript stays

There are two ways to write such code. In the one of `tea.direct.js` a state writes straight to the text that shows it, as Svelte does. For that the compiler has to know where each value ends up, also through `children`, variables, and functions that somebody else calls. In the other one components run as they are, and only their JSX becomes something else. That can't go wrong in the same way: what a component does is what its source does.

The second one is done. What it costs, for the app of `tea.jsx`, in the same browser of 6.1 KB in JavaScript:

| | with React | `--direct` | by hand |
|---|---|---|---|
| the script of the app, minified | 224,009 bytes | 9,934 | 667 |
| the same with gzip | 69,464 bytes | 4,875 | 380 |
| steps of the machine for loading | 77,199,663 | 4,098,823 | 1,027,186 |
| steps for a click | 4,898,879 to 5,050,545 | 1,122,330 to 1,164,198 | 212,587 to 224,009 |

The first one can come on top, for values of which the compiler knows where they go. The check doesn't mind which of the two it gets.

The check says that the pages with React and without show the same for any number of clicks. It took 6:36 minutes for `tea.jsx` and 5:18 for `hooks.jsx`, which has context, `memo`, a reducer, refs and effects. In Chromium 157 both show the same after each of 40 clicks. In Chromium 159, Firefox 162 and WebKit 2413 that was tried with the version before, which had fewer attributes. Coordinator's decision, Jan 1 2027.

### DEC-2 — Libraries use React as apps do

Measured on Jan 1 2027. 22 popular libraries were bundled with their latest versions, and searched for what they use of React beside the plain hooks. None touches what React calls internal (`__CLIENT_INTERNALS_…`, or the fibers on the nodes of a page). Some look at `$$typeof`, which says whether a value is an element.

- Nothing beside plain hooks: zustand, jotai, @tanstack/react-query, react-hook-form, react-window, react-virtualized-auto-sizer.
- `Children` or `cloneElement`: react-router, framer-motion, @radix-ui/react-dialog, @headlessui/react, formik, react-i18next, react-helmet-async, react-dnd, recharts, @mui/material, antd.
- Classes: react-router, framer-motion, react-select, formik, react-helmet-async, recharts, antd.
- `createPortal`: @radix-ui/react-dialog, @headlessui/react, react-select, recharts, @mui/material, antd.
- `Suspense` or `lazy`: react-router, swr, react-select, formik, @emotion/react, react-helmet-async, recharts, @mui/material, antd.
- `findDOMNode`: antd.

These are words that are in the bundles, not what an app that uses the library runs.

So FR10 asks for no cases of single libraries. What they need beside hooks are constructs that apps have, too: classes, portals, and changing elements that somebody else has made. Coordinator's decision, Jan 1 2027.

### DEC-1 — Tried by hand first

`tests/page/tea.direct.js` is the app of `tea.jsx` as one would like the compiler to write it: 981 bytes. Tried on Jan 1 2027 against the same app with React DOM 19.3.1:

| | with React | direct code |
|---|---|---|
| the page, with 5.6 KB that play the browser | 710,788 bytes | 6,614 bytes |
| steps of the machine for loading | 77,175,627 | 943,822 |
| steps for a click | 4,874,594 to 5,026,260 | 183,155 to 194,663 |

The check says that both show the same for any number of clicks, in the engines of all three browsers. It refuses a version that forgets to take the mark from the step before. It took six and a half minutes for both.
