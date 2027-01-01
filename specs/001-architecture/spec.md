**ID**: `001-architecture` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: lean-web (github.com/vjeux/lean-web), lean-web-facts (github.com/vjeux/lean-web-facts)

# Architecture

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

React Compiler (https://react.dev/learn/react-compiler) makes components and hooks remember values between renders. vjeux, Dec 31 2026: "implement all the proofs needed to be able to build the react compiler and all its passes in a safe way". The real one relies on the Rules of React: rendering has no side effects, props and state are never changed, the same inputs give the same output. It checks some of that by looking at the code. Here these rules are facts about the program, proved from the steps of ECMA-262, and a function whose facts can't be proved is left alone.

## Terms

- **The machine**: lean-web's, which runs the steps of ECMA-262. It is the only definition of what JavaScript does.
- **Render**: one call of a component or a hook.
- **Cache**: the array that `c(n)` of `react/compiler-runtime` returns. React keeps them for each instance of a component, one for each call of `c` in a render, in their order, and may give new, empty ones at any time.
- **Block**: a piece of a function whose results are kept in the cache. Its **dependencies** are the values that decide whether it runs again.
- **Reuse**: an object of an earlier render stands in the place of one that this render would have made.
- **Rule**: one of the Rules of React (https://react.dev/reference/rules), as a statement about the runs of a program.
- **The graph**: the function as blocks of instructions with jumps between them (React Compiler's HIR). **The tree**: the function as nested statements with its blocks marked (its ReactiveFunction).
- **Fact**: what holds in every run of the program, with its proof (lean-web-facts).

## Requirements

- **FR1 — Lean, on lean-web-facts.** One dependency, at a pinned commit, which brings lean-web. Everything is stated about lean-web's machine in the end. The graph and the tree have a meaning of their own, and a theorem MUST tie it to the machine at both ends of the compiler.
- **FR2 — What safe means.** `def ReactCompiler.Safe (src out : Source) : Prop` MUST say, on the machine and without mentioning the compiler: whoever calls the functions of the program, in any order, as often as they like and with any values, and whenever they throw a cache away, each run with `out` is one that `src` can have **if objects may be reused**. A run of `src` with reuse is one of the machine with one more kind of step: objects that a render has made, and that nobody else has seen, are replaced by objects that an earlier render of the same function has made, with the same contents, everywhere. Two objects stay two. None of these is changed afterwards. For the forms in between, `ReactCompiler.Safe` says the same of any meaning of the instructions, and `ReactCompiler.Covers` puts such steps together. So a pass MUST keep the runs with reuse, too, not only those without. The earlier render can be one of another instance of the component, which is more than React's cache does: each instance has its own. And a cache keeps objects alive that would be garbage without it, which a program can find out with WeakRef and FinalizationRegistry. Functions of such a program MUST be left alone. Such a run and the one of `out` MUST agree on what is returned, what is thrown, what changes in objects that were there before, and what is asked of the outside, up to where the objects are in memory. Comparing two objects gives the same in both, since the comparison comes after the reuse in both.
- **FR3 — Exact.** `def ReactCompiler.Exact (src out : Source) : Prop` MUST say that nobody can tell the two apart, by comparing objects either. It follows from `Safe` where a fact says that nobody compares an object that was reused with another one, uses it as a key of a Map or a Set, or gives it to somebody unknown.
- **FR4 — The main theorem.** `theorem ReactCompiler.compile_safe : ∀ src, Relied src → Safe src (compile src)`, where `Relied src` are the rules that the output relies on (FR8) and nothing else. For each function the compiler MUST say whether its output is exact, safe, or left alone, why, and which rules it relies on. By default it relies on none that isn't proved for this program, and leaves alone what would need one. Whoever wants more remembered can name the rules that it may rely on, and the theorem says which ones these are.
- **FR5 — The same dependency is the same value.** A block is skipped only when each dependency is the same by SameValue. `===` says that *0* and *-0* are the same. So the output MUST compare in a way that tells them apart, unless a fact says that the value is never *-0*.
- **FR6 — What can't be seen may do anything.** A function that isn't in the input, a getter, a Proxy, a global that somebody can replace: without a fact or a rule about it, it may run any code. The compiler MUST NOT assume silently that a call is pure because it happens in a render.
- **FR7 — Deciding needs no proof, changing does.** Which values are worth remembering and how instructions are grouped is a question of speed: a pass that decides it is not trusted. What is decided goes through one check, whose theorem says that the blocks it accepts are safe (spec 002 FR2). A pass that changes the function MUST have a theorem that its meaning stays the same.
- **FR8 — The rules are definitions.** Each rule that a theorem needs MUST be a definition about the runs of a program in `lean/ReactCompiler/Rules.lean`, with the sentence of React's documentation that it comes from: a render changes nothing that was there before it; with the same props, state and context it gives the same; what was given to React, or came from it, is never changed. What React itself does (each instance has a cache of its own that nobody else changes) is said in the same way, as lean-web does it for its own facts about React (lean-web spec 053 FR5), until React itself runs on lean-web. A rule is proved for a whole program with lean-web-facts, or named in `Relied`. There MUST be a program for each rule that breaks it and comes out wrong when the compiler relies on it.
- **FR9 — Every construct.** Every instruction and every terminal of the graph MUST have a meaning, or stop the compiler for this function with its name. No silent default.
- **FR10 — Measured.** The inputs of React Compiler's own test suite, at a pinned commit, MUST be run: how many functions come out exact, safe and alone, the reasons by how often they occur, and how many values are remembered compared with the real compiler. Functions that we leave alone and it compiles come first in that report.
- **FR11 — With the whole page, no rule.** When all the JavaScript of a page is there, React's own included, nothing MUST be taken for granted of it. One check runs the page as it is written beside the compiled one, with values that stand for many, and says whether both show the same however often the visitor does something (the certificates of lean-js-minifier's spec 030 FR13, which belong into lean-web-facts). Its theorem is about the two texts. So a yes rests on no rule of FR8, and on no step of the compiler, `lower` included. It says more than `Safe`: an effect that runs less often, and that somebody can see, is a no. Where the check says no, the compiler MUST give up blocks until it says yes. The check MUST take the output of other compilers, too.

## The layers

1. **Memory** (`lean/Facts/Memory/` in lean-web-facts): what a piece of a run reads and changes. When everything that it reads is the same, its result is the same, up to where the new objects are. What it doesn't have isn't changed. And the other half: a run goes on alike when objects that are never changed share an address, except where it compares them.
2. **Flow** (`lean/ReactCompiler/Core.lean`, `lean/ReactCompiler/Flow/`): what a function does, apart from what its instructions do; the graph and the tree for any kind of instruction, what they mean, and the passes that change only the control flow or the variables.
3. **Code** (`lean/ReactCompiler/Code/`): the instructions of React Compiler, what each means on the machine, from the source to the graph and from the tree to the output, and the passes that change single instructions.
4. **Blocks** (`lean/ReactCompiler/Blocks/`): effects, aliases, dependencies, the check of a block, and the theorem that a block that passes it can be skipped.
5. **The compiler** (`lean/ReactCompiler/Compile.lean`): the passes in React Compiler's order, and the main theorem.
6. **Without React** (`lean/ReactCompiler/Direct.lean`, `direct/index.js`): JSX as templates, and the code that shows them (spec 003).

## Rules

- No `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of. Theorems rest on `propext`, `Quot.sound` and `Classical.choice` at most.
- For every theorem that the main one rests on, an example MUST show what it refuses: a wrong version of the pass for which it could not be proved.
- The specs say what is, and change in the same commit as the code. A verification plan names the theorems.
- Every tool is a Lean program of the package. No scripts.
- The repository is public. Nothing in it names anything that isn't.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lakefile.toml` has one `require`; `def ReactCompiler.Code.Setting.meaning` is what the instructions mean on the machine, `theorem ReactCompiler.Code.Setting.likeness_lawful` that nobody can tell two worlds apart that differ only in where the objects are and in what nobody can get to; `def ReactCompiler.Code.Setting.exact` is lean-web's machine with an engine's limits and time zones, which has all that these theorems ask for (`theorem Facts.Memory.came`, `theorem Facts.Memory.exact_cells` and `theorem Facts.Memory.more` of the library's spec 026), for every host that can't tell where the objects are and has only those that it got (`structure ReactCompiler.Code.Host`, with `def ReactCompiler.Code.printing` as one); `lake exe react-compiler-check runs tests/runs/*.js` (whole scripts run as lean-web runs their source and with their functions as graphs, and print the same); TODO the theorems of both ends (spec 002 FR3) | proof, conformance |
| FR2, FR3 | `def ReactCompiler.Safe` and `def ReactCompiler.Exact` for any meaning and any user of the functions, `theorem ReactCompiler.Exact.safe`, `theorem ReactCompiler.Covers.trans`; the three components of the README in the small language of `ReactCompiler.Small`: `theorem ReactCompiler.Small.Examples.zero_safe` and, with `===`, `zero_not_safe`, `same_safe`, `same_not_exact`, `effect_safe`, `effect_not_exact`; TODO the two for the machine, `theorem ReactCompiler.Safe.exact` | proof, unit |
| FR4 | `theorem ReactCompiler.Code.Compiled.safe` for the part between the graphs and the trees (spec 002); TODO `theorem ReactCompiler.compile_safe`, `def ReactCompiler.Relied` | proof |
| FR5 | `theorem ReactCompiler.Blocks.check_safe` is about programs that skip a block when the dependencies are the same values; `theorem ReactCompiler.Small.Examples.zero_not_safe`: with `===`, a program that keeps all rules comes out wrong; TODO `theorem ReactCompiler.same_dependency`, that the output compares so | proof |
| FR6, FR7 | TODO spec 002 | proof |
| FR8 | `inductive ReactCompiler.Rules.Rule` has the rules that the theorem about the blocks needs, each a statement about the runs in which objects may be reused; `theorem ReactCompiler.Small.Examples.all_needed`: for each of them there is a program that keeps all others, whose blocks the check accepts, and that isn't safe; `def ReactCompiler.Blocks.remembering` has what React does with the caches | proof |
| FR9 | `def ReactCompiler.Graph.Terminal.exit` has a case for each terminal, and `def ReactCompiler.Code.Op.plan` one for each instruction: those that have no meaning yet stop | proof |
| FR10 | `lake exe react-compiler-check fixtures <directory>` counts, for modules in which JSX is calls already, how many functions `lower` makes graphs of, the reasons for the others, how many of the graphs become text again, and graphs that can't be right whatever the source is. It doesn't run them. On Jan 1 2027, of the 1,871 inputs of React Compiler at `599f5cd016e136d27f191af4312be13d20284397` (`compiler/packages/babel-plugin-react-compiler/src/__tests__/fixtures/compiler`): 89 have syntax that wasn't translated (Flow's `component`, `hook` and `match`, JSX tags with a namespace), and 4 can't be read (`using`, TypeScript's namespace exports). In the other 1,778, of 1,654 functions in inputs that React Compiler compiles 1,585 become graphs, and of 306 in inputs that it refuses 265. All 1,850 become text again. 236 of them have a mistake (spec 002 FR6) and are left alone, and the other 1,614 go through the whole compiler. 1,194 of these remember something, 1,901 blocks in all, and 417 have no block that they could remember. Of the other three one gives an argument with `...` to a hook. For one the check can't say that the text is the same: there a constant became an operand, and the text has it in another order. And for one the check of the blocks accepts them in the tree, and refuses them when the text was read again. To get the same inputs: `@babel/core` 8.1.9 with `preset-react` 8.1.5 (`runtime: "automatic"`) and, for `.ts` and `.tsx`, `preset-typescript` 8.1.8; the others are read with Babel's plugins `jsx` and `flow`, and every type annotation, type import and type declaration is dropped; a first line with a comment that has an `@` stays the first line, since it has the options. TODO exact, safe and alone, and the comparison with what the real compiler remembers | conformance |
| FR11 | `theorem ReactCompiler.Whole.compile_same`: for every text of a page, what comes out is that text, or the two can stand for each other; `lake exe react-compiler-page test tests/whole/*.js` compiles whole pages, each of which has to remember as many blocks as its first line says: one that breaks the Rules of React gives up a block, and one that asks a server stays as it is (DEC-7); `tests/page/build.js` makes the pages of DEC-6, and `lake exe facts-check named --page button <folder>/tea.js <folder>/tea/*.js` in lean-web-facts, and the same for the others, answers as the names of the files say; `lake exe react-compiler-check needs <directory>` counts what the remembered blocks of one module need of the others | proof, conformance |

## Decision log

### DEC-7 — The compiler asks the check

`react-compiler-page` takes a page as a bundler makes it: one script with all that it needs. It finds the components and hooks by the names of what they read (`useState`, `jsx`), compiles each with as many blocks as it can, and asks the check of lean-web-facts whether the page shows the same. If not, it tries half of the blocks, and so on. What it gives back has the proof in it (`structure ReactCompiler.Whole.Checked`), so a wrong guess costs blocks or time and is never a wrong page.

- **What it says.** `compile_same` is about every text and every engine that the check knows, and has no hypothesis: no Rule of React, nothing about React, nothing about `lower`. It doesn't say that much is remembered.
- **When it changes nothing.** Where a script asks for something that the page of the check doesn't have, such as `fetch`, a timer or what somebody types, the check can't follow it, and the page comes out as it was. The program says so.
- **Who keeps the cache.** React does, when the page has its `c` of `react/compiler-runtime` somewhere. Otherwise a state has it: `useState(() => …)[0]`.
- **How a component is found.** A minifier gives most names another one, but not those of properties. So a component is what `jsx` gets as its type, and a function that calls hooks and is called itself is a hook. Functions within React's own modules are left alone: these are the blocks of statements that touch its `__CLIENT_INTERNALS_…`.
- **What it costs,** measured on Jan 1 2027: with a React of 50 lines 3 to 13 seconds, with React DOM 19.3.1 in the page 6 minutes and 9 GB for `zero.jsx`, and 12 minutes and 13 GB for `hooks.jsx` (6 minutes and 6 GB when the page is minified), each with one question. `pushes.jsx` takes 7 questions and 22 minutes.
- **Given up first** are blocks by halves, and not by what the check has seen. A search that goes by the first thing that is different would ask less often. Coordinator's decision, Jan 1 2027, to begin with the simple one.

### DEC-6 — With the whole page, the rules go

vjeux, Jan 1 2027: "Can we prove that the transform is safe instead of relying on the rules of react?"

For one module by itself nobody can. `function List({items}) { return <ul>{items.map((i) => <li>{i}</li>)}</ul>; }` shows something else when it's compiled and another module pushes into `items`, and `List` doesn't tell whether one does.

For a whole page one can. Tried on Jan 1 2027 with the check that lean-js-minifier has for its own output. Five small apps, each in one file with a React of 50 lines, were compared with the same page after its components were compiled. Nobody told the check what React is, or that there are rules:

| | React Compiler 1.0.0 | compiled here |
|---|---|---|
| keeps the rules | the same, for any number of clicks | the same |
| changes an array after it was a prop | not the same | not the same |
| shows the first value of a Map, `const [first] = users.values()` | not the same | the same |
| tells *0* and *-0* apart | not the same | the same |
| has an assignment that throws and is caught | not the same | the same |

With the real React DOM 19.3.1 in the page the answers are the same. `tests/page/build.js` makes these pages, with 77 lines of JavaScript in them that play the browser (`browser.js`). The app of `hooks.jsx`, with context, `memo`, a reducer, refs and two kinds of effects, shows the same compiled here and compiled by React Compiler 1.0.0. Loading such a page takes the machine 77 million steps and a click 5 million, and the check 5 to 30 minutes.

What is missing for a real app:
- **A page that lean-web makes itself,** in place of the 77 lines (lean-web-facts spec 027). Of 66 things that React and its apps ask of a browser lean-web has 34 on Jan 1 2027.
- **What comes from outside:** timers, a text that the visitor types, an answer from a server, the clock (the same spec).
- **States without an end,** such as a list that gets longer with each click. Then one object in the check has to stand for many (lean-web-facts spec 028).

For a page that is too large for that, the rules themselves can be proved from the places in the program that change an object. What a module needs of the others was counted: of the 2,203 blocks that are remembered in React Compiler's own test inputs, 1,433 need nothing but that nobody changes the objects that they made, and that React is the one who calls the component. 526 call a function of which nothing is known. Coordinator's decision, Jan 1 2027.

### DEC-5 — React counts

`c(n)` doesn't say who asks. React gives the first call of `c` in a render the first cache of this instance, and the second one the second. So when a block that calls a component is skipped, the next call gets the wrong cache. Tried on Dec 31 2026 with `babel-plugin-react-compiler` 1.0.0 and React 19.3.1:

```jsx
function First({x}) {
  return <b>first {x} </b>;
}
function Second({y}) {
  return <i>second {y} </i>;
}
function Both({x, y}) {
  const a = First({x});
  const b = Second({y});
  return <p>{a}{b}</p>;
}
```

Rendered with `{x: 5, y: 1}` and then `{x: 5, y: 5}`, it shows `first 5 second 5` in the end. Compiled, it shows `first 5 first 5`. So `ReactCompiler.Blocks.remembering` counts as React does, and two rules are about that: a render calls no component and no hook but with an instruction for it, and the same hooks come in the same order each time (`ReactCompiler.Rules.Rule.alone`, `ReactCompiler.Rules.Rule.order`).

### DEC-4 — JSX is what Babel makes of it

ECMA-262 has no JSX. What it means is what Babel's automatic runtime makes of it: calls of `jsx` and `jsxs` from `react/jsx-runtime`. So the input has these calls, and the compiler takes them for React Compiler's `JsxExpression`. The output has them, too, and whoever wants JSX there can have it printed. A reader for JSX itself can come later. Coordinator's decision, Dec 31 2026.

### DEC-3 — What can't be proved is named

A component by itself says little about the functions that it calls and about who changes its props. The real compiler relies on the Rules of React there, and most components would be left alone without them. So each rule is a statement about runs, and the theorem says which ones an output relies on. With the whole program at hand they can be proved, and then nothing is assumed. Nothing is relied on by default. Coordinator's decision, Dec 31 2026.

### DEC-1 — A repository of its own

vjeux, Dec 31 2026: "You can have a vjeux/lean-react-compiler mit public repo if useful". What holds in every run of a program goes to lean-web-facts, where the minifier uses it, too.

### DEC-2 — Safe allows reuse, exact doesn't

Remembering an object changes how often an effect runs that has it as a dependency. That is what the compiler is for, and no compiler that remembers objects can keep it the same. So `Safe` says exactly what may be different, an object of an earlier render in the place of a new one, and nothing else. Where nobody compares objects, the output is exact. Coordinator's decision, Dec 31 2026.
