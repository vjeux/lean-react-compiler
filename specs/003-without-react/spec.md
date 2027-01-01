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
- **FR4 — State.** `useState` and `useReducer` become variables. Updates MUST be done where React does them: after all listeners of an event, each function with what the one before it gave, and none when the state is the same by `Object.is`.
- **FR5 — What is computed.** `useMemo`, `useCallback`, `useContext`, `memo`, `useId` and hooks that people write MUST become plain code that runs when something that it depends on has changed.
- **FR6 — Effects and refs.** What runs before the page is shown and what runs after it, each cleanup, and each ref MUST come in React's order, children before parents.
- **FR7 — Lists of any length.** A list that grows with each click or comes from a server has no greatest length. The check MUST say yes for all lengths at once (lean-web-facts spec 028), and the direct code MUST change only the items that have changed.
- **FR8 — Waiting.** `Suspense`, `lazy`, `use` and transitions depend on what comes first: an answer, a click, a timer. The output MUST show the same in every order that can happen (lean-web-facts spec 027). Where React is free to choose, as when it goes on with a transition, one of its choices is enough.
- **FR9 — Errors.** Error boundaries and class components MUST be converted or keep the root on React. An exception that nobody catches MUST be reported as it was.
- **FR10 — Libraries.** A library is JavaScript like the app, and MUST be compiled together with it. None MAY need a case of its own in the compiler.
- **FR11 — Measured.** For each app in `tests/page`, and for one real app: how many components are converted, the bytes of the page, and the steps of the machine for loading and for each event, with and without React.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `theorem ReactCompiler.Direct.correct`; `tests/page/build.js` makes the page of `tea.jsx` with the real React beside `tea.direct.js`, which was written by hand, and beside one that forgets an update (DEC-1) | proof, conformance |
| FR2 | TODO a page with a component that can't be converted | conformance |
| FR3 to FR6, FR8, FR9 | TODO one app in `tests/page` for each construct, which shows the order of what happens | conformance |
| FR7 | TODO an app whose list grows with each click | conformance |
| FR10 | DEC-2; TODO an app with two libraries | conformance |
| FR11 | DEC-1; TODO a table in the README | integration |

## Decision log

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

The check says that both show the same for any number of clicks, in the engines of all three browsers. It refuses a version that forgets to take the mark from the step before. It took six and a half minutes for both. For this lean-js-minifier's check was built with one guard loosened: names that no engine has on a built-in object are missing there, and the public one stops at them for now.
