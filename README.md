# lean-react-compiler

The passes of [React Compiler](https://react.dev/learn/react-compiler), written in Lean, each with a proof that it doesn't break the component it compiles.

React Compiler makes components remember values between renders, so that React has less to do. It is right for components that keep to the [Rules of React](https://react.dev/reference/rules), and it finds only some of those that don't. Here a function is changed only when a theorem says that the change is safe for it. Otherwise it comes out as it is. What the theorem takes for granted of the rest of the program, such as that nobody changes an object that went into JSX, is written down as [statements about its runs](lean/ReactCompiler/Rules.lean), each with the rule of React that it stands for.

**Status: started on Dec 31 2026. It compiles, and what comes out remembers:** of the 1,850 functions in React Compiler's own test inputs that get this far, the check accepts 2,231 of 2,470 blocks, and 1,390 functions can remember something. What is proved is the way between the compiler's two forms of a function. That a function gets into the first form right is tested and not proved yet. The [specs](specs) say what has to be proved.

What there is so far:

- **A block can be skipped.** `theorem ReactCompiler.Blocks.check_safe`: a program whose blocks pass one check, and that keeps the Rules of React, does only what it can do as it is written when objects are reused. The rules are [statements about runs](lean/ReactCompiler/Rules.lean), and none of them can go: for each there is [a program](lean/ReactCompiler/Small/Examples.lean) that breaks only this one, and that comes out wrong. The instructions have to keep some laws, and those of JavaScript do (`theorem ReactCompiler.Code.Setting.footing_lawful`), on lean-web's own machine (`def ReactCompiler.Code.Setting.exact`). That rests on a theorem about every step of every program: it changes nothing that it has no way to, and gives away nothing else (`theorem Facts.Memory.came` of lean-web-facts). The [passes that choose the blocks](lean/ReactCompiler/Choose) follow the original and need no proof, since the check decides. Of the 2,470 blocks that they choose in React Compiler's own test inputs it accepts 2,231. It's enough that the function as it was read keeps the rules, since the passes keep them. `theorem ReactCompiler.Code.Compiled.safe` says all of this at once, for everything between the two ends.
- **Thirteen passes that change a function keep what it does**, also when objects are reused: `theorem ReactCompiler.EnterSSA.correct`, `theorem ReactCompiler.DeadCodeElimination.correct` and the others in [Flow](lean/ReactCompiler/Flow). One check goes through a function before and after a pass at once and accepts only what does the same (`theorem ReactCompiler.Plan.simulates`). Where it refuses, the function stays as it was. What these theorems ask of the instructions holds for those of JavaScript (`theorem ReactCompiler.Code.Setting.known_right`).
- **`useMemo` and `useCallback` can go**, where a block remembers the same. Taken for granted is that React may throw away what it keeps for them. Proved is that the function without them does only what the source can do when React does that (`theorem ReactCompiler.Graph.Forget.covers`).
- **The instructions of JavaScript**, each as an algorithm in the notation of ECMA-262, run by lean-web's machine. `theorem ReactCompiler.Code.Setting.likeness_lawful`: nobody can tell two worlds apart that differ only in where the objects are and in what nobody can get to.
- **From the compiler's form to text** nothing has to be trusted: the text is read again, and what came of it is the last version of the function that all checks look at, with its blocks (`theorem ReactCompiler.Tree.agreesApart_agrees`). So `theorem ReactCompiler.Code.Compiled.safe` is about the text that comes out. [Texts that are wrong in one place](lean/Tests/Text.lean) are refused, one that forgets a dependency among them.
- **What the theorem says of a component is tried, too.** 3,000 components were made by chance, all of which keep the Rules of React. 2,281 of them remembered something, 8,561 blocks in all, and each showed in six renders what it shows without a cache. A compiler that forgets one dependency is found out by every second of these components.
- **From the source to the compiler's form.** Tested, not proved: scripts and random functions run as their source, as the compiler's form, as the text that comes out, and compiled, and the four are compared. That has found more than ten mistakes so far, each a wrong graph without a word (`tests/runs/found.js`). Until this part has a theorem, it's the weakest one, and everything rests on it.

- **A component with a mistake is left alone**, and the compiler says what is wrong and where, with React Compiler's own text. It says the same as the original for each of the [mistakes](lean/ReactCompiler/Validate) that both look for, in all of the original's test inputs but one.

## Why a proof

All of these were tried with `babel-plugin-react-compiler` 1.0.0 and React 19.3.1, each rendered a few times with and without the compiler. The first one is ordinary code:

```jsx
function First({users, title}) {
  const [first] = users.values();
  return <p>{title}: {first}</p>;
}
```

It keeps the Rules of React. With a Map of two names, and another title in each render, it shows *Ada* each time. Compiled, it shows *Ada*, then *Grace*, and then nothing: the compiler keeps the iterator that `users.values()` has made, and each render takes the next value out of it. Here it comes out right. Who takes a value out of an object changes it, and the check lets no block remember an object that is changed after the block.

```jsx
function Zero({x}) {
  const box = {x};
  return <p>{String(1 / box.x)}</p>;
}
```

Rendered with `0` and then with `-0`, it shows `Infinity` and then `-Infinity`. Compiled, it shows `Infinity` both times: the compiler keeps `box` when `x` is the same by `===`, and `0 === -0`.

```jsx
function Same({x}) {
  const box = {x: 1};
  const [first] = useState(box);
  return <p>{String(first === box)}</p>;
}
```

It shows `true` and then `false`, since each render makes a new object. Compiled, it shows `true` both times.

```jsx
function Effect({log}) {
  const box = {a: 1};
  useEffect(() => { log("effect"); }, [box, log]);
  return null;
}
```

In three renders the effect runs three times. Compiled, it runs once. This one is what the compiler is for. But whether it's harmless depends on the effect, so it has to be said exactly what may change, and proved that nothing else does.

In a small language that has just enough for them, the last three are [theorems](lean/ReactCompiler/Small/Examples.lean): which ones are safe, which ones aren't exact, and that `Zero` needs another comparison than `===`.

Compiled here and rendered with the same React:

| | As it's written | React Compiler | Here |
|---|---|---|---|
| `Zero` with `0`, `-0` and `-0` | `Infinity`, `-Infinity`, `-Infinity` | `Infinity`, `Infinity`, `Infinity` | `Infinity`, `-Infinity`, `-Infinity`, and the third render makes nothing new |
| `Same`, twice | `true`, `false` | `true`, `true` | `true`, `true` |
| `Effect`, three times | the effect runs three times | once | once |

A fifth one was wrong here, too, until Jan 1 2027. Libraries write `const sync = React.useSyncExternalStore || shim` at the top of a module, since not every version of React has that hook. Both compilers took `sync(…)` for a plain call and put it into a block, and then the component never shows a new value of the store. React Compiler 1.0.0 still does that. To be fair, the Rules of React forbid to [pass hooks around as values](https://react.dev/reference/rules/react-calls-components-and-hooks#never-pass-around-hooks-as-regular-values). But they also say that such a component isn't optimized, and it is, without a word. Here a variable that gets a hook counts as one now ([tests](lean/Tests/Hooks.lean)). It came to light when `@mui/material` ran [without React](#without-react).

[Spec 002](specs/002-passes/spec.md) has more components for which the original shows something else than the source. Here all of them show what the source shows.

This is what comes out for `Zero`, with the lines broken:

```js
import { c as _c } from "react/compiler-runtime";
import { jsx } from "react/jsx-runtime";

function Zero(t0) {
  const $ = _c(5);
  const { x } = t0;
  if ($[1] === $[0] || _changed($[1], x)) {
    const box = { x };
    $[1] = x;
    $[2] = box;
  }
  const box = $[2];
  const t2 = String(1 / box.x);
  if ($[3] === $[0] || _changed($[3], t2)) {
    const t3 = jsx("p", { children: t2 });
    $[3] = t2;
    $[4] = t3;
  }
  const t3 = $[4];
  return t3;
}

function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
```

## Without the Rules of React

`theorem ReactCompiler.Code.Compiled.safe` is about one module, and takes for granted that the rest of the program keeps the rules. One module can't tell: this component shows something else when it's compiled and another module pushes into `items`.

```jsx
function List({items}) {
  return <ul>{items.map((item) => <li>{item}</li>)}</ul>;
}
```

**With the whole page at hand nothing has to be taken for granted.**

```
lake build react-compiler-page && lake exe react-compiler-page page.js -o out.js
```

This takes a page as a bundler makes it, one script with all that it needs, React included, and compiles the components and hooks in it. Then it asks whether the page still shows the same, and gives up blocks until the answer is yes. `theorem ReactCompiler.Whole.compile_same` is about every script: what comes out is the script itself, or shows the same in the engine of each of three browsers (V8, SpiderMonkey, JavaScriptCore), **whatever the visitor clicks and however often**. It has no hypothesis. Nobody has to keep the Rules of React, and nothing is taken for granted of React or of this compiler.

The answer comes from a check in [lean-web-facts](https://github.com/vjeux/lean-web-facts#ask-whether-two-scripts-do-the-same), which has a theorem of its own. It knows nothing of React and doesn't ask who wrote the second script, so it can look at the output of other compilers, too. Here are five small apps, each in one file with a React of 50 lines, and the same pages with their components compiled. The last column is what `react-compiler-page` keeps of the blocks:

| | React Compiler 1.0.0 | Here, as a module | Here, as a page |
|---|---|---|---|
| a list whose current step moves with each click | the same | the same | 6 of 6 blocks |
| an app that changes an array after it was a prop, against the rules | **not the same** | **not the same** | 5 of 6, and the page shows the same |
| `First` from above | **not the same** | the same | 5 of 5 |
| a component that tells *0* and *-0* apart | **not the same** | the same | 3 of 3 |
| an assignment that throws and is caught | **not the same** | the same | 2 of 2 |

These take 3 to 13 seconds each. The block that the second one gives up is the one that remembers `items.map(…)`. They are in [tests/whole](tests/whole), and one of them is there minified, too.

**With the real React DOM 19.3.1 in the page** it's the same question about 710 KB of script, and the answer takes longer. One run each, one after the other, on a machine where others work, too:

| | Blocks | Pages that were checked | Time | Memory |
|---|---|---|---|---|
| the component that tells *0* and *-0* apart | 3 of 3 | 1 | 3 minutes | 9 GB |
| an app with context, `memo`, a reducer, refs and effects ([hooks.jsx](tests/page/hooks.jsx)) | 14 of 14 | 1 | 9 minutes | 15 GB |
| the app that breaks the rules | 4 of 6 | 7 | 12 minutes | 9 GB |

Minified, the page of `hooks.jsx` has 228 KB in place of 712. It keeps 13 of 13 blocks, in 5 minutes and with 6 GB.

The last one has to give up one block more here: when the element `<List items={items} />` is the same one as before, this React doesn't call `List` again.

**What the page is.** The theorem is about [lean-web](https://github.com/vjeux/lean-web)'s model of the three engines, and about a page with one button, or with `--dom` about lean-web's own DOM. React DOM asks a browser for more than a button, so in these three pages 77 lines of JavaScript play the browser ([browser.js](tests/page/browser.js)). What a real browser does beyond that is not said.

**What it can't do yet** is a page that gets something from outside: an answer of a server, a timer, or a text that somebody types. The check can't follow that, so such a page comes out as it was, and the program says so ([tests/whole/asks.js](tests/whole/asks.js)). [Spec 001](specs/001-architecture/spec.md) has what is missing (FR11, DEC-6).

[tests/page](tests/page) has the apps and [a program](tests/page/build.js) that makes the pages of them.

## Without React

**Some apps need no React at all.** With `--direct` the JavaScript of a component stays, and its JSX becomes templates. The elements of a template are made once, and after that only the values that have changed are written. What the page needs for that is in [direct/index.js](direct/index.js), and an app gets only the parts of it that it uses:

| [An app](tests/page/tea.jsx) whose list changes with each click | with React DOM 19.3.1 | without |
|---|---|---|
| its script, minified | 224 KB | 10.6 KB |
| a click, in steps of ECMA-262 | 4.9 to 5.0 million | 1.2 to 1.3 million |

The check says that nobody can see a difference, however often they click. In place of a real browser both pages have [a small one](tests/page/browser.js) in JavaScript, which has clicks and little else. The check says the same of an app with context, `memo`, a reducer, refs and effects (`hooks.jsx`). Nothing is taken for granted of React there, since the real one is on the page that it compares with. 10,000 apps that were made by chance do the same with React and without, too, down to the order in which effects run. In Chromium each attribute that React DOM knows gets [the same out of each kind of value](tests/page/attributes.js), and [a page of form fields](tests/page/fields.js) does the same with the same keys and clicks.

**A whole page can lose its React, and only when that's safe.** This takes one script as it's on a web site, React DOM included, minified or not:

```
lake build react-compiler-page && lake exe react-compiler-page --direct page.js -o out.js
```

It finds the modules of React in it, whichever bundler has put them there, and takes them out. Then it asks the check whether both pages show the same, whatever somebody clicks and however often. Only then does the page come out without React, and that has [the same theorem](#without-the-rules-of-react) as the pages above, without a hypothesis. For six apps of [tests/page](tests/page) with React DOM 19.3.1 the answer is yes, also when they're minified. It took 2 to 14 minutes each, [all of them](tests/page/whole.js) at the same time on one machine. One of these apps breaks a rule of React.

**Libraries come along.** A bundler puts an app and its libraries into one module, with React outside, and `--direct` converts that:

```
esbuild app.js --bundle --format=esm --external:react --external:react-dom --outfile=all.js
lake build react-compiler && lake exe react-compiler --direct all.js -o out.js
```

No library has a case of its own. [Small apps](tests/libraries/list.js) with 23 popular ones do the same with React DOM and without, in Chromium, Firefox and WebKit, after each step of what somebody does in them. That's tried and not proved. Some of them, minified:

| An app with | with React DOM | without React |
|---|---|---|
| zustand | 225 KB | 12 KB |
| react-redux | 236 KB | 37 KB |
| react-router | 268 KB | 77 KB |
| react-hook-form | 273 KB | 73 KB |
| @mui/material | 500 KB | 307 KB |
| antd | 630 KB | 436 KB |

These are tests and no proofs: one list of steps for each, and not every page. `react-compiler --direct` takes whole pages with React in them, too, and then asks nobody. [Pages by esbuild, rolldown, rollup and webpack](tests/bundlers/bundlers.js) did the same after it. [Spec 003](specs/003-without-react/spec.md) has the others, and what each of them needs of React.

An app that uses something that isn't done yet keeps React, and the compiler says what it is: `Suspense` and `useTransition` are among these. Of the 740 components in the tests of React Compiler 508 need no React, and 229 more need it only for something of another module. [Written by hand](tests/page/tea.direct.js) the app of the first table has 667 bytes, and a click takes a fifth of the steps. So there is more to gain.

## What is proved of what

- JavaScript is what [lean-web](https://github.com/vjeux/lean-web) runs: the steps of ECMA-262 themselves.
- What holds in every run of a program is in [lean-web-facts](https://github.com/vjeux/lean-web-facts): what a call can change, and what its result depends on.
- Here are the compiler's two forms of a function, what they mean, and the passes. [Spec 001](specs/001-architecture/spec.md) says what "safe" is, and [spec 002](specs/002-passes/spec.md) has every pass with what it needs.

Every theorem rests on `propext`, `Quot.sound` and `Classical.choice` alone.

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-react-compiler && cd lean-react-compiler
lake build
lake build react-compiler-check && lake exe react-compiler-check runs tests/runs/*.js
lake exe react-compiler-check random 0 1000
lake exe react-compiler-check components 0 1000
lake exe react-compiler-check fixtures <directory>
```

The second line runs whole scripts four times: as they are, with their functions in the compiler's form, with the text that comes out of it, and compiled. All four have to print the same. The third one does that with functions that are made by chance. The fourth one makes components by chance that keep the Rules of React, and renders each six times with other props: with its blocks it has to show the same as without. The last one counts how many functions of some modules go through the compiler, and says why the others don't.

To compile a module in which JSX is calls of `react/jsx-runtime` already:

```
lake build react-compiler && lake exe react-compiler in.js -o out.js
```

It says of each component and hook how many blocks it remembers, or why it remembers none, or why it's left alone. For a whole page there is `react-compiler-page`, [see above](#without-the-rules-of-react): `lake exe react-compiler-page test tests/whole/*.js`.

With `--direct` the module comes out without React. It imports `react-compiler/direct`, which is [direct/index.js](direct/index.js), and so does whoever calls `createRoot`.

MIT licensed. The passes follow those of React Compiler, which is MIT licensed, too (Copyright (c) Meta Platforms, Inc. and affiliates).
