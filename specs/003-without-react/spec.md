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

**What the page needs beside that** is in `direct/index.js`: 9.4 KB when it's minified, and up to 33 KB for a page that uses all of it. It runs a component again when its state, a context or its properties have changed, writes what has changed, and does all of it in the order of React.

**Attributes and events.** React DOM writes some attributes in a way of their own: `disabled` is there or not, `0` in a `style` has no unit and `4` has, a link runs no code. There is a function for each of these ways, and a module brings only those that it needs: `_writers.disabled = _flag`. The fields of a form, `<svg>`, and events like `onMouseEnter`, which React DOM makes out of others, come in the same way. Where the properties aren't written out (`{...props}`), or nobody knows what the type is (`const Tag = isLink ? "a" : Row`), all of that comes along, and the page finds out what it needs.

**Libraries.** An app and its libraries become one module by a bundler, with React outside: `esbuild app.js --bundle --format=esm --external:react --external:react-dom`. `--direct` converts that module, and has no case for any library (DEC-4). In a bundle React has many names, and functions have variables with the same ones. So each variable gets a name of its own first, and its old one back at the end (`lean/ReactCompiler/Direct/Names.lean`). Then `r.useState`, `(0, r.useState)` and `useState2` all become `useState` (`React.lean`).

**A whole page.** `--direct` also takes a page as it's on a web site: one script with React DOM in it (`def ReactCompiler.Direct.withoutReact`). Each module of React is a function there, which sets `exports.useState` and so on. No minifier changes the names of these properties, and that's how they are found, together with texts like `react.transitional.element`. They go, with the functions that the bundler has put around them. What the page uses of `direct/index.js` takes their place. `node tests/bundlers/bundlers.js` tries this with what esbuild, rolldown, rollup and webpack write, minified and not.

**The page decides.** `react-compiler-page --direct page.js -o out.js` makes such a page, asks the check of spec 001 FR11 whether it shows the same as the page with React, and gives it back only then. Blocks come first, and are given up as far as the check wants it. Where something needs React, or the check says no, the page goes the way that it goes without `--direct`. `theorem ReactCompiler.Whole.compile_same` holds for whatever `--direct` makes.

**Elements as values.** Some programs look at elements, as in `child.props.title`, or copy them with `cloneElement`. Only a module that does this calls `looks()`, and then an element has `type`, `props`, `key`, `ref` and `$$typeof` as in React. In all others it's just a template with its values.

**Classes** have all methods that React has for them, the older ones too, and can catch errors. As in React, an update in which a component throws is done once more before the error counts.

**What isn't done yet.** An app that uses one of these keeps React, and the compiler says which one it is and in which function (`def ReactCompiler.Direct.whyNot`).

1. `Suspense`, `lazy`, `useTransition`, `useDeferredValue`, `useOptimistic`, `useActionState`, `useEffectEvent`, `Activity`, `ViewTransition`, and forms with a function as their `action`.
2. `<html>`, `<head>` and `<body>`, elements with `is` or a hyphen in the name, style sheets with a `precedence`, scripts with `async`, `onSelect` and `onBeforeInput`.
3. `hydrateRoot`, components of a module that isn't in the same bundle, and a page in more than one script.

A program that has React as an object, as in `{ ...React }`, gets all that is there. What is missing says so when it's called.

Of the 740 components in React Compiler's own test inputs, 508 need no React today. 229 more need it only for something of another module, which is nearly always the one that those tests share. 3 need it for the rest of this list (`lake exe react-compiler-check direct <directory>`).

**It can do something else than React in these cases**, and then the check of the page says no:

- A rule of React is broken: a hook in a condition, two children with the same key, an object as a child. React has an error for some of these.
- An event sets a state to what it is, and then something that is no event sets it to something else. React does the next update in two steps, and its effects don't wait until the page is shown.
- `onClick={() => { setN(n + 1); startTransition(() => setM(m + 1)); }}`: React shows the new `n` with the old `m` first, and then both. Here both come at once. A transition that comes alone is the same in both.
- `use(promise)` gives the value of a promise when it's there, and throws when it has to be waited for.
- In a page without a class a component that throws runs once, and in React twice. Nothing catches the error in such a page, so both show nothing after it. `function Bad() { LOG("runs"); throw new Error("no"); }` shows it.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem ReactCompiler.Whole.compile_same`, with any function in the place of `--direct`: what comes out is the page itself, or shows the same; `node tests/page/whole.js` asks `react-compiler-page --direct` about eight apps with the real React DOM, minified and not: six come out without React, one keeps it since the check says no, and one since it uses something that isn't done (DEC-5) | proof, conformance |
| FR2 | `def ReactCompiler.Direct.whyNot` says what a module needs React for, and then `--direct` writes nothing; `lake exe react-compiler-check direct <directory>` counts that; TODO a page with two roots, one of which keeps React | conformance |
| FR3 | `node tests/page/attributes.js` gives every attribute that React DOM knows, on 17 elements, 18 kinds of values, with React DOM and without, in Chromium; `node tests/page/fields.js` gives the fields of a form, styles, links and the focus the same keys and clicks in both, and compares the document, the fields, the selection and what the listeners say; with `wrong` the first one puts 6 mistakes into `direct/index.js` and the second one 10, and each is found | conformance |
| FR3 to FR6, FR9 | `node tests/page/random.js 0 10000` plays apps that are made by chance with React DOM and without, and compares what the page shows, which nodes are still the same, and in which order effects, listeners, refs and the methods of classes run, also when something is thrown in one of them and when a class catches that; `node tests/page/random.js wrong` puts 27 mistakes into `direct/index.js`, and each is found | conformance |
| FR7 | lists are in `random.js`; TODO an app whose list grows with each click, for the check | conformance |
| FR8 | TODO | conformance |
| FR10 | `node tests/libraries/libraries.js` plays an app with each of 23 libraries with React DOM and without, in Chromium, and compares the document, the fields, the focus, the styles and a log after each step; `node tests/bundlers/bundlers.js` does that with whole pages by four bundlers; `node tests/page/rest.js` does the same with an app that uses what libraries use of React: classes, error boundaries, portals, stores, ids, and elements as values; with `wrong` it puts 16 mistakes into `direct/index.js`, and each is found; `node tests/page/pages.js <directory>` makes a page of each of these apps that plays it by itself and says what came of it, for browsers that nobody drives | conformance |
| FR11 | DEC-1, DEC-3; TODO one real app | integration |

## Decision log

### DEC-5 — A page comes out without React when the check says so

On Jan 1 2027, each app of `tests/page` with React DOM 19.3.1 in it, as the bundler writes it and minified (`node tests/page/whole.js`). All sixteen ran at the same time on a machine with 176 cores, where others worked, too. So the times are much longer than that of one alone. They go from the source to the answer.

| | the page | without React | minutes | minified, the page | without React | minutes |
|---|---|---|---|---|---|---|
| `tea` | 711.4 KB | 21.8 KB | 12.1 | 230.6 KB | 21.7 KB | 10.0 |
| `hooks` | 712.6 KB | 42.6 KB | 10.1 | 231.1 KB | 42.0 KB | 7.5 |
| `first` | 710.8 KB | 21.3 KB | 14.4 | 230.3 KB | 21.2 KB | 11.3 |
| `zero` | 710.6 KB | 20.9 KB | 3.1 | 230.2 KB | 20.8 KB | 1.7 |
| `caught` | 710.7 KB | 20.8 KB | 3.5 | 230.3 KB | 20.7 KB | 2.1 |
| `pushes` | 710.9 KB | 20.5 KB | 4.9 | 230.3 KB | 20.4 KB | 3.2 |
| `text` | 710.4 KB | React stays | 4.0 | 230.2 KB | React stays | 1.8 |
| `later` | 710.4 KB | React stays | 13.0 | 230.2 KB | React stays | 8.2 |

5.6 KB of each page play the browser.

`pushes` breaks a rule of React, and the check says no to the page with all six blocks. Without any, the component that gets a changed array runs as often as in React, and the check says yes. So a page that breaks the rules comes out right, too. `text` shows how long the text of its own component is, which changes with the templates, and the check says no. `later` uses `useDeferredValue`.

What is missing is the list above under "What isn't done yet": `Suspense`, `lazy`, transitions and a page in more than one script are the largest parts of it. Coordinator's decision, Jan 1 2027.

### DEC-4 — One way for all libraries

Each library has a small app in `tests/libraries/list.js`, and a list of what somebody does in it. On Jan 1 2027 all 23 did the same with React DOM 19.3.1 and without React, in Chromium 157 and 159, Firefox 162 and WebKit 27.2. The sizes are those of the whole app, minified.

In WebKit the apps of `framer-motion`, `react-spring`, `@headlessui/react` and `antd`, which all animate something, were different at first. They were so with React twice, too, and without React twice: this browser gives a new window no frame for the first 150 ms, and the first run of a page was looked at before that. Now each look waits for some frames.

| Library | What its app has of React beside plain hooks and `createElement` | with React | without |
|---|---|---|---|
| zustand 5.1.1 | `useSyncExternalStore` | 225 KB | 12 KB |
| jotai 3.1.1 | `use` | 232 KB | 34 KB |
| react-redux 9.3.3 | `forwardRef`, `useSyncExternalStore`, `version` | 236 KB | 37 KB |
| swr 2.5.1 | `use`, `useId`, `useSyncExternalStore` | 237 KB | 46 KB |
| @tanstack/react-query 5.109.0 | `useSyncExternalStore` | 260 KB | 61 KB |
| react-hook-form 7.94.0 | nothing | 273 KB | 73 KB |
| formik 2.4.9 | classes, `Children`, `forwardRef`, `useImperativeHandle` | 266 KB | 72 KB |
| react-select 5.10.2 | classes, `createPortal`, `forwardRef` | 316 KB | 124 KB |
| react-window 2.5.7 | `useImperativeHandle`, `useSyncExternalStore` | 242 KB | 43 KB |
| react-virtualized-auto-sizer 2.0.5 | nothing | 230 KB | 30 KB |
| styled-components 6.7.0 | nothing | 254 KB | 56 KB |
| @emotion/react 11.14.0 | `forwardRef` | 252 KB | 61 KB |
| @radix-ui/react-dialog 1.3.8 | `Children`, `cloneElement`, `createPortal`, `flushSync`, `forwardRef`, `isValidElement` | 285 KB | 93 KB |
| @headlessui/react 2.2.10 | `cloneElement`, `createPortal`, `flushSync`, `forwardRef`, `isValidElement`, `useId`, `useSyncExternalStore` | 333 KB | 139 KB |
| react-spring 10.0.4 | `forwardRef`, `unstable_batchedUpdates` | 267 KB | 68 KB |
| framer-motion 15.0.4 | classes, `Children`, `cloneElement`, `forwardRef`, `isValidElement`, `useId` | 376 KB | 182 KB |
| react-dnd 16.0.1 | `cloneElement`, `isValidElement` | 257 KB | 60 KB |
| react-i18next 18.0.5 | `Children`, `cloneElement`, `isValidElement`, `useSyncExternalStore` | 294 KB | 97 KB |
| react-router 8.5.5 | `startTransition` | 268 KB | 77 KB |
| react-helmet-async 3.2.0 | classes, `Children`, `version`, `<title>` and `<meta>` | 243 KB | 49 KB |
| recharts 3.11.3 | classes, `Children`, `cloneElement`, `createPortal`, `forwardRef`, `isValidElement`, `useImperativeHandle`, `useSyncExternalStore` | 727 KB | 530 KB |
| @mui/material 9.6.0 | `Children`, `cloneElement`, `createPortal`, `forwardRef`, `isValidElement`, `useImperativeHandle`, `version` | 500 KB | 307 KB |
| antd 6.7.5 | classes, `Children`, `cloneElement`, `createPortal`, `flushSync`, `forwardRef`, `isValidElement`, `useId`, `useImperativeHandle`, `useSyncExternalStore`, `version` | 630 KB | 436 KB |

What it doesn't say: an app uses only a part of its library, and these do only what is in their list. One of them, `react-dnd`, drags nothing, since its apps need a mouse.

Large modules take time. `antd` has 3.3 MB and 630 components and hooks here, and takes 52 seconds on a machine with many cores, `recharts` 70. Most of that is the proof that single large functions do the same after the passes. All functions are compiled at the same time. Coordinator's decision, Jan 1 2027.

### DEC-3 — The JavaScript stays

There are two ways to write such code. In the one of `tea.direct.js` a state writes straight to the text that shows it, as Svelte does. For that the compiler has to know where each value ends up, also through `children`, variables, and functions that somebody else calls. In the other one components run as they are, and only their JSX becomes something else. That can't go wrong in the same way: what a component does is what its source does.

The second one is done. What it costs, for the app of `tea.jsx`, in the same browser of 6.1 KB in JavaScript:

| | with React | `--direct` | by hand |
|---|---|---|---|
| the script of the app, minified | 224,009 bytes | 10,574 | 667 |
| the same with gzip | 69,464 bytes | 5,116 | 380 |
| steps of the machine for loading | 77,199,663 | 4,282,513 | 1,027,186 |
| steps for a click | 4,898,879 to 5,050,545 | 1,244,206 to 1,286,866 | 212,587 to 224,009 |

The first one can come on top, for values of which the compiler knows where they go. The check doesn't mind which of the two it gets.

The check says that the pages with React and without show the same for any number of clicks. It took 6:35 minutes for `tea.jsx` and 5:19 for `hooks.jsx`, which has context, `memo`, a reducer, refs and effects. In Chromium 157 and 159, Firefox 162 and WebKit 27.2 both show the same after each of 40 clicks. Coordinator's decision, Jan 1 2027.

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
