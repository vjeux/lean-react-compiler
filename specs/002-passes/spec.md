**ID**: `002-passes` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001

# The passes

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Every pass of React Compiler, in three parts that can be built side by side, and what has to be proved for each. The names are those of the pipeline of github.com/facebook/react at commit `599f5cd016e136d27f191af4312be13d20284397` (`compiler/packages/babel-plugin-react-compiler/src/Entrypoint/Pipeline.ts`), whose documentation is in `docs/passes` there.

Each pass is one of three kinds:

- **changes**: it gives another function. Needs a theorem that the meaning stays the same.
- **decides**: it finds out something, or chooses what to remember. Not trusted: what it says goes through a check that has a theorem (FR2).
- **refuses**: it stops the compiler for functions that break a rule. Where a theorem needs the rule, it MUST say: what this accepts has the property. Where no theorem needs it, it is advice, and needs none.

## Requirements

- **FR1 — One theorem for each pass that changes the function.** `theorem ReactCompiler.<Pass>.correct` MUST say, for every function that satisfies the pass's input conditions, that the two programs are the same (`ReactCompiler.Same`), and that what the new one does when objects are reused, the old one can do when objects are reused (`ReactCompiler.Covers`). Both follow from one relation between the places of the two functions (`ReactCompiler.Simulates`). A pass that moves things around MAY have its result checked instead of a proof of its own: `ReactCompiler.Plan.holds` compares two functions, in either form, and says yes only when they do the same. Input conditions are checked by a function with a theorem, or proved of the pass before. When a check says no, the function is left as it was.
- **FR2 — One check for the blocks.** `def ReactCompiler.Blocks.check` MUST decide of a tree with its blocks: each block only reads its dependencies and what never changes; it changes only what it makes; what it makes is changed by nobody after the block; it calls no hook; it asks nothing of the outside; and whatever is used of it later is in the cache. `theorem ReactCompiler.Blocks.check_sound` MUST say that such a block can be skipped when its dependencies are the same. What the passes that decide have found out comes along as a guide (`ReactCompiler.Blocks.Guide`): for each variable the blocks whose objects one reaches from it, and for each block those whose objects are in its own. The check trusts none of it and sees for each instruction that it's right. Then none of these passes needs a theorem of its own.
- **FR3 — Both ends.** `theorem ReactCompiler.lower_correct` MUST tie the meaning of a graph to the machine: a graph that `lower` makes does what its text does, for every function, or by a check that runs for each function that is compiled and has a theorem. The other end MUST need no theorem of its own: the text that comes out is read and made a graph again, and the check of FR1 compares that with the graph that it was written from. A function that a check refuses is left alone.
- **FR5 — The rules are about the source.** The blocks are in the tree that the passes have made, and the Rules of React are about what people write. `theorem ReactCompiler.Rules.Kept.pass` MUST say that a program which keeps the rules still keeps them after a pass that goes along with it, when each instruction stays what it is for React (`ReactCompiler.Rules.pairing`). The source MUST NOT stop (`ReactCompiler.Rules.NeverStops`): where nothing is known of it, a rule says nothing of what comes after. What stops a run of JavaScript is listed under "What the check of the blocks wants".
- **FR4 — Order.** The compiler runs the passes in React Compiler's order, with the same options. Where a pass is left out or done in another way, this spec says why.
- **FR6 — Mistakes.** A function in which React Compiler finds a mistake MUST be left alone, and the compiler MUST say what is wrong and where, with the text that React Compiler has for it.

## The list

### Flow: control flow and variables

- changes: `pruneMaybeThrows`, `mergeConsecutiveBlocks`, `enterSSA`, `eliminateRedundantPhi`, `constantPropagation`, `deadCodeElimination`, `pruneUnusedLabelsHIR`, `buildReactiveScopeTerminalsHIR`, `buildReactiveFunction`, `pruneUnusedLabels`, `propagateEarlyReturns`, and before the way back to text `rewriteInstructionKindsBasedOnReassignment`, `pruneUnusedLValues`, `extractScopeDeclarationsFromDestructuring`, `stabilizeBlockIds`
- decides: `alignMethodCallScopes`, `alignObjectMethodScopes`, `alignReactiveScopesToBlockScopesHIR`, `mergeOverlappingReactiveScopesHIR`, `flattenReactiveLoopsHIR`, `flattenScopesWithHooksOrUseHIR`
- refuses: `assertConsistentIdentifiers`, `assertTerminalSuccessorsExist`, `assertTerminalPredsExist`, `assertValidBlockNesting`, `assertWellFormedBreakTargets`, `assertScopeInstructionsWithinScopes`

Each one that changes a function is the original's algorithm, and what it gives goes through the check. At the top of each file is what is done in another way.

The others work on tables beside the graph: `ReactCompiler.Scopes` has the scope of each variable and the instructions of each scope. What they say is taken as advice, and no theorem speaks of it. `flattenReactiveLoopsHIR` and `flattenScopesWithHooksOrUseHIR` give a new graph, which goes through the check as well.

**Where the original isn't right for every JavaScript program.** Each of these was rendered with and without React Compiler, at the pinned commit and as published in 1.0.0, which give the same.

- `enterSSA` and `deadCodeElimination`: when an instruction throws, `catch` gets the variables as they would be after it. Here that leaves out the `1`. This shows `1`, and nothing when it's compiled:
  ```jsx
  function Component() {
    let a = 1;
    try { ({ a } = null); } catch {}
    return <p>{a}</p>;
  }
  ```
- `constantPropagation`: a variable of the module is taken for a constant. This shows `1`, and `2` when it's compiled:
  ```jsx
  let count = 1;
  function add() { count = count + 1; }
  function Component() {
    const before = count;
    add();
    return <p>{before}</p>;
  }
  ```
- `deadCodeElimination`: an instruction whose value nobody uses is left out also when it can throw, or call a function of the program (`a.b`, `a + b`). This throws a `TypeError` when there is no `user`, and shows `done` when it's compiled:
  ```jsx
  function Component(props) {
    props.user.name;
    return <p>done</p>;
  }
  ```
- `deadCodeElimination`: a name that nobody uses is taken out of a pattern. This logs `one` and `two`, and only `one` when it's compiled:
  ```jsx
  function* numbers() { console.log('one'); yield 1; console.log('two'); yield 2; }
  function Component() {
    const [first, second] = numbers();
    return <p>{first}</p>;
  }
  ```
- `inferMutationAliasingEffects`: code can run that nobody calls: a getter, `valueOf`, `toString`, an iterator, a trap of a proxy. The original expects that only of iterators, and not in all places. Everywhere else an instruction only looks for it, and the block has only the call that makes the object. Of the 44 components in `tests/runs/hidden.js`, each written with JSX and rendered with React 19.3.1, 23 show something else when they are compiled. This one shows `1a` and then `1b` when `name` changes, and `1a` and then `b` when it's compiled, since nothing is left in the generator:
  ```jsx
  function* numbers() { yield 1; yield 2; }
  function Component({ name }) {
    const [first] = numbers();
    return <p>{first}{name}</p>;
  }
  ```
  The same with a Map, which is ordinary code: `const [first] = users.values()` shows the first value, the second one in the next render, and then nothing.
- `inferMutationAliasingEffects`: a regular expression is taken for a value like a number. But with the flag `g` or `y` it knows where it stopped, and `re.test(text)` goes on from there. The expression is remembered, and the calls are in a block of their own. This shows `truetrue` for the texts `abca` and then `aa`, and `truetrue` and then `falsetrue` when it's compiled:
  ```jsx
  function Component({ text, name }) {
    const re = /a/g;
    const one = re.test(text);
    const two = re.test(text);
    return <p>{String(one)}{String(two)}{name}</p>;
  }
  ```
- `propagateEarlyReturns`: a function returns early when a variable isn't a certain symbol, and everybody can get that symbol. This shows `Symbol(react.early_return_sentinel)`, and nothing when it's compiled:
  ```jsx
  const none = Symbol.for('react.early_return_sentinel');
  function useNames(isNone) {
    const [name] = useState('a');
    const names = [];
    if (isNone) return none;
    names.push(name);
    return names;
  }
  function Component() {
    return <p>{String(useNames(true))}</p>;
  }
  ```

**Where ours does less**, without being more right: a nested function doesn't know the constants of the one around it, `x++` isn't evaluated, and a variable that a nested function captures and doesn't use stays captured. `Same` and `Covers` are about a function wherever it's called from, with any values for what it captures, so each of these would need a statement about the two together.

**How often it comes to the same.** For each pass, the graph that React Compiler has before it, for each of its own test inputs (`src/__tests__/fixtures/compiler`), goes through ours, and the result is compared with its own up to the numbers of variables and blocks. The knowledge of the instructions is the original's here (`a.b` can be left out, and so on), so that only the algorithms are compared. How to get these numbers is under "Blocks".

| Pass | Inputs | The same | Another one |
|---|---|---|---|
| `pruneMaybeThrows`, first and second time | 2,000, 1,988 | 2,000, 1,988 | 0 |
| `mergeConsecutiveBlocks` | 1,998 | 1,998 | 0 |
| `enterSSA` | 1,997 | 1,988 | 9: what a handler gets, and a variable that is written in a nested function, which is a place in the store here |
| `eliminateRedundantPhi` | 1,997 | 1,997 | 0 |
| `constantPropagation` | 1,997 | 1,975 | 22: constants in nested functions, `x++`, and arithmetic that wasn't tried |
| `deadCodeElimination` | 1,988 | 1,937 | 51: patterns, and 3 where the original runs `optimizeForSSR` before it |
| `rewriteInstructionKindsBasedOnReassignment` | 1,987 | 1,987 | 0 |
| `alignMethodCallScopes`, `alignObjectMethodScopes`, `alignReactiveScopesToBlockScopesHIR`, `mergeOverlappingReactiveScopesHIR` | 1,987 | 1,987 | 0 |
| `pruneUnusedLabelsHIR`, `flattenReactiveLoopsHIR`, `flattenScopesWithHooksOrUseHIR` | 1,987 | 1,987 | 0 |
| `buildReactiveScopeTerminalsHIR` | 1,987 | 1,967 | 20: an instruction within `try` keeps its handler when its block is cut |
| `buildReactiveFunction` | 1,986 | 1,984 | 2: an instruction within `try` is another sequence here |
| `propagateEarlyReturns` | 1,986 | 1,944 | 42: all that return early |
| `pruneUnusedLabels`, `pruneUnusedLValues`, `extractScopeDeclarationsFromDestructuring`, `stabilizeBlockIds` | 1,986 | 1,986 | 0 |

The check accepts all of ours, but for `buildReactiveFunction` on the 20 graphs that lost a handler in the pass before: a tree can't lose it.

The passes that refuse say the same as the original for each of the inputs that come as far as the scopes. In one thing ours asks for more. `assertWellFormedBreakTargets` looks at all statements, and the original only at those that aren't within another one.

On the graphs that come from our own `lower`, `lake exe react-compiler-check flow <directory>` runs the ten passes that need no blocks one after the other, and counts what the check refuses: nothing, for 2,978 functions of the same inputs.

### Blocks: what changes, and what depends on what

- decides: `inferTypes`, `analyseFunctions`, `inferMutationAliasingEffects`, `inferMutationAliasingRanges`, `inferReactivePlaces`, `inferReactiveScopeVariables`, `memoizeFbtAndMacroOperandsInSameScope`, `propagateScopeDependenciesHIR`, `pruneNonEscapingScopes`, `pruneNonReactiveDependencies`, `pruneUnusedScopes`, `mergeReactiveScopesThatInvalidateTogether`, `pruneAlwaysInvalidatingScopes`

The passes that decide are in `ReactCompiler.Choose`, and do the same as the original, but for one thing: they expect that code runs which nobody calls ("What the check of the blocks wants" says where). For the table below that is turned off (`hiddenCode`), and for the mistakes in the source, too. Nobody has to trust these passes, and no theorem speaks of them. They look at an instruction as `InstructionValue` does (`ReactCompiler.Choose.Look`), so that they can be run on the graphs of the original.

Each pass gets what the original has before it, for each of its own test inputs, and what it gives is compared with what the original has after it: the types, what each instruction does with its values, until when each of them can change, the scopes with what they depend on and what they give.

| Pass | Inputs | The same | Another one |
|---|---|---|---|
| `inferTypes` | 1,997 | 1,995 | 2: what the original knows of Reanimated is left out |
| `analyseFunctions` | 1,996 | 1,996 | 0 |
| `inferMutationAliasingEffects` | 1,988 | 1,986 | 2 with Reanimated |
| `inferMutationAliasingRanges` | 1,988 | 1,986 | the same 2 |
| `inferReactivePlaces` | 1,988 | 1,988 | 0 |
| `inferReactiveScopeVariables`, `memoizeFbtAndMacroOperandsInSameScope` | 1,981 | 1,981 | 0 |
| `propagateScopeDependenciesHIR` | 1,987 | 1,986 | 1: `a?.b` there and `a.b` here, where something reads from `a` in any case |
| `pruneNonEscapingScopes` | 1,986 | 1,985 | 1 with Reanimated |
| `pruneNonReactiveDependencies`, `pruneUnusedScopes`, `mergeReactiveScopesThatInvalidateTogether`, `pruneAlwaysInvalidatingScopes` | 1,986 | 1,986 | 0 |

To get these numbers, where the compiler is that of a build of React's sources at the commit above, with Babel 7.29, and the inputs are its `src/__tests__/fixtures/compiler`:

```
node tests/original/graphs.js <compiler> <inputs> <output>
lake exe react-compiler-check original <output>
```

One thing is different: what `pruneNonEscapingScopes` gives up stays in the tree as a `prunedScope`, since the check wants to know which instructions belong together also when nobody remembers them.

**How many blocks are remembered.** `def ReactCompiler.Code.passes` runs all passes, from the graphs of `lower` to trees with blocks. `lake exe react-compiler-check blocks <directory>` does that for each function of some modules, asks the checks, and says why a block is refused. With the beginning of a file's name it prints the trees, too. Of 1,850 functions in the inputs of React Compiler's tests 1,460 get blocks, 2,470 in all. The check lets 1,390 functions remember some of them, 2,231 blocks. (The 236 functions with a mistake are among these, though the compiler leaves them alone.) 202 blocks run in every render, since they depend on all of `props` or on another object that is new each time. When a block can depend on any path, as in the original, 96 of them will be left. Today it depends on `props.a` when it loads that before it does anything else (`loadBefore`): then the load comes before the block. Of the 424 blocks that have a path in the original 139 don't need the object that the path begins with. What the check refuses in the other 70 functions, whatever the blocks are:

- a look at an object of another scope (26). Some of these values are no objects, and that isn't seen.
- a call of an unknown function with an object of another scope (18).
- a call of a known function that changes something, with an object of another scope (13).

Of the blocks that it refuses, 80 are within another one that is remembered, which is no loss, 20 write a variable that is written elsewhere, too, and 16 make something that only `useRef` gets.

### Validate: mistakes in the source

- refuses: `validateHooksUsage`, `validateLocalsNotReassignedAfterRender`, `validateNoRefAccessInRender`, `validateNoSetStateInRender`, `validateNoFreezingKnownMutableFunctions`, `validateExhaustiveDependencies`, and what `inferMutationAliasingRanges` finds on its way; only when somebody asks for it `validateNoCapitalizedCalls`, TODO `assertValidMutableRanges`
- as advice: `validateNoJSXInTryStatement`, `validateStaticComponents`, TODO `validateNoSetStateInEffects`, `validateNoDerivedComputationsInEffects`

For a function with a mistake `def ReactCompiler.Code.compile` gives no trees, but a list of complaints (`structure ReactCompiler.Complaint`): what is wrong, and what is to say about which places. The texts are the original's, and `def ReactCompiler.Refusal.printed` writes them as people know them, with the lines of the source around each place. These passes are in `ReactCompiler.Validate`. No theorem speaks of them. A mistake that they miss is a rule that the program breaks, and the theorems are about programs that keep the rules.

On its own test inputs they say what the original says, the same complaints with the same places, in the same order:

| What is wrong | Functions | The same |
|---|---|---|
| something is changed that nobody may change, such as props, a state, a value of the module, or what went into JSX (`inferMutationAliasingRanges`) | 72 | 71, and 1 with Reanimated |
| a hook is called in a condition, in another function, or not at all (`validateHooksUsage`) | 58 | 58 |
| a ref is read or written during a render (`validateNoRefAccessInRender`) | 38 | 38 |
| a function that is called after the render writes a variable of the component (`validateLocalsNotReassignedAfterRender`) | 14 | 14 |
| a function that changes a local value is given to a hook or to a component (`validateNoFreezingKnownMutableFunctions`) | 14 | 14 |
| each render sets a state (`validateNoSetStateInRender`) | 13 | 13 |
| the array of `useMemo` or `useCallback` has something missing, or too much; the same for `useEffect` when somebody asks for it (`validateExhaustiveDependencies`) | 17 | 17 |
| a component is called, and not written as JSX (`validateNoCapitalizedCalls`) | 3 | 3 |
| a component is made in a render (`validateStaticComponents`) | 9 | 9 |
| JSX within `try` (`validateNoJSXInTryStatement`) | 2 | 2 |

Beside 284 of these inputs there is the text that people see. Printed from the same complaints, ours is the same for 281, but for the number of marks below the lines in the middle of a longer place, which Babel 7 takes from another line. In the other 3 the original leaves out the name of the file at a place.

From the graphs of our own `lower`, 236 of the 1,850 functions have a mistake. Two things are missing there:

- TODO the places. The syntax tree of lean-web-facts has none, so each complaint comes without the lines of the source.
- TODO `validateUseMemo`, and the body of the function in a `useMemo`. It's looked at as a function that is called there, and not as code of the component (`inlineImmediatelyInvokedFunctionExpressions`).

### Code: single instructions, and both ends

- changes: `lower`, `dropManualMemoization`, `inlineImmediatelyInvokedFunctionExpressions`, `optimizePropsMethodCalls`, `optimizeForSSR`, `outlineJSX`, `nameAnonymousFunctions`, `outlineFunctions`, `promoteUsedTemporaries`, `renameVariables`, `pruneHoistedContexts`, `codegenFunction`
- refuses: `validateContextVariableLValues`, `validateUseMemo`, `validatePreservedManualMemoization`; only for tests `validateSourceLocations`

`lower` makes the same blocks as React Compiler's `BuildHIR.ts`. Where the instructions there come in another order than JavaScript runs them, or do something else, these are different:

- `a.b = c`: `a` is evaluated before `c`, not after it.
- `o[k] += c` and `o[k]++`: one instruction reads the property and gives the key (`loadForUpdate`), so that `k` becomes text once, and only after `o` was looked at.
- `o.k++`: an instruction of its own makes a Number or a BigInt of the old value (`update`). React Compiler adds 1 with `+`, which makes `"31"` of `"3"`.
- `{ ...a, b: f() }`: the properties of `a` are copied before `f` is called (`extend`). There, one instruction makes the whole object when all values are there. In `{ [k]: f() }` the key becomes one before `f` is called (`toKey`), and in a template each value becomes text before the next one is evaluated (`toText`), if it isn't text already. `` `${a}` `` alone is `toText`, and `-5` is a constant. So a text that comes out has the same instructions again when it's read.
- `{ a: { b }, c } = o`: `o.c` is read after `b`. The same goes for a part that is written to a variable which somebody else can see, for a default that does something or reads a variable that a later part writes, and for a variable that is written twice.
- `a?.b.c`: only the part with the question mark can end the chain.

`jsx(tag, { … }, key)` is one instruction, and so is `jsxDEV`. The function is an import from `react/jsx-runtime`. JavaScript reads it before the properties are evaluated, and the instruction does that right before the call, as if it weren't a variable at all. The same goes for `Fragment`. So no block depends on them. That is the same as long as nobody changes what React exports while a component renders, which is taken for granted here.

These can't be written in the right order yet, and the function is left alone: an array pattern with a part that somebody can see before the next one is there, an object pattern with a rest and such a part, something that does anything after a spread among arguments or elements, and a `case` that isn't a plain value. A variable that could be read before it's declared is a mistake in most programs, and a graph has no meaning for it. So a function with one is left alone, and so is one with a parameter that a parameter before it uses. A `for (x of xs)` is left alone, too: when it's left early, by a `break` or since something was thrown, its iterator has to be closed, and a tree can't say that yet. The others that are left alone: functions that are `async` or generators, `this`, `arguments`, a direct call of `eval`, classes, getters and setters in a literal, `finally`, a `throw` within `try`, tagged templates, `import.meta`, `new.target`, patterns with computed names, a function that captures the variable of a `for`, a function expression that uses its own name, and function declarations within a block of sloppy code.

`codegenFunction` makes a syntax tree again, which lean-web-facts prints. It can take any tree, so that a program can go through both ends without a pass in between:

- A value that is used once stands where it's used, as long as everything still happens in the same order. So `o.m(f(x))` comes back as it was. What is done between two operands for its effect alone goes before a comma. All other values get a variable.
- `o.m(a)`, `o.k += a`, `o[k]++` and `o.k ??= a` are several instructions, and become one expression again. Where something came between them that can't stand there, the function is left alone.
- A variable that is used outside of the block that declares it is declared further out.
- A function keeps its `name`, where another name for its variable would change it: `function f() { … }` with its own name, or `{ f: () => x }["f"]`.
- A function keeps what it captures, also when a pass has dropped what it did with that: `function () { …; return x; y }`. The captured variables are in the order of their declarations.
- At the end a pattern gets its defaults back, a parameter that the first line takes apart becomes the pattern, and a variable gets the name that it has in the source, where that hides nothing (`Code/Tidy.lean`).
- The instructions of an iterator have no text yet.

**A block that is remembered, as text** (`Code/Memo.lean`):

```js
import { c as _c } from "react/compiler-runtime";

function Box(t) {
  const $ = _c(4);
  const { a, b } = t;
  if ($[1] === $[0] || _changed($[1], a) || _changed($[2], b)) {
    const box = [a, b];
    $[1] = a;
    $[2] = b;
    $[3] = box;
  }
  const box = $[3];
  …
}

function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
```

- The cache is asked for in the first line. React counts who asks for one in a render and doesn't know who that is, so the function asks before it can end or call a hook.
- `$[0]` is never written. All places of a new cache have the same in them, so the first test says whether the block has never run. The original looks for a certain symbol there, which a program can have for a value, too.
- `0` and `-0` are two values for a program, and the same for `===`. `NaN` is one value, and for `===` it isn't the same as itself. So `_changed` says what `Object.is` says, without asking for a global. `useMemo` compares in that way, too.
- The cache is written at the end of the block. When something throws in it, or the function ends there, nothing was written, and the block runs again the next time. Where a block ends the function early, `propagateEarlyReturns` has made that a value that the block gives.
- What a block gives has the same name after it, in another variable.
- A block that gives or needs a variable which a function captures and somebody writes later is given up: such a variable is no value, and the cache can't have it.
- A block that runs between reading a method and calling it is given up, too: `o.m(a)` is one expression, and no other one reads `m` first and then calls it with `o`. It's the same with a key that becomes text before a block.
- A region that was given up is no text. Where the check of the blocks needs to know which instructions it has, `codegen` puts marks around it, which are no part of the text.
- Only components and hooks remember something, and functions with `"use memo"`. Outside of a render React throws when somebody asks for a cache.
- A function that is called like one in its own module, and that isn't a hook by its name, asks for no cache. When the caller skips it in one render, the next one who asks gets its cache. And a function that calls one which has hooks, and isn't a hook by its name, remembers nothing, since that call has to happen in every render. React's rules forbid both, but here it can be seen in the source. With the original this shows `first 5 second 5`, and `first 5 first 5` when it's compiled and `y` was another number before:
  ```jsx
  function First({x}) { return <b>first {x} </b>; }
  function Second({y}) { return <i>second {y} </i>; }
  function Both({x, y}) { const a = First({x}); const b = Second({y}); return <p>{a}{b}</p>; }
  ```
- The same goes for a hook with another name, as libraries have it for older versions of React: `const sync = React.useSyncExternalStore || shim`. Each variable of a module that gets a hook as its value somewhere counts as one (`def ReactCompiler.Code.Entry.hiddenHooks`, `lean/Tests/Hooks.lean`). With the original this shows a new value of the store each time it changes, and the first one for ever when it's compiled. So it's with `const sync = useSyncExternalStore` and `const { useSyncExternalStore: sync } = React` at the top of a module, and with other hooks. `import { useSyncExternalStore as sync }` is fine there, and in the component itself the original finds the first of these. The Rules of React say "Never pass around Hooks as regular values", so it promises nothing for such a module. They also say that React doesn't optimize such a component, and here it does.
  ```jsx
  import * as React from "react";
  const sync = React.useSyncExternalStore;
  function Now({store}) { return <p>{sync(store.subscribe, store.get)}</p>; }
  ```
  What can't be seen in the module stays: `hooks.state(0)` with an object that somebody else has made, or a hook as a property of a component. That is against the [Rules of React](https://react.dev/reference/rules/react-calls-components-and-hooks#dont-dynamically-use-hooks), and the check of a whole page finds it.

Nobody has to trust any of this. What was written is parsed, and `lower` makes a graph of it, in which such an `if` is a block again. (Five random functions were wrong when printed without that check: something that came right before a method was lost, or a name was read before it was written. With it, none of them was ever an output.) This graph and its tree are two more versions of the function: the check of `Flow` compares the graph with the tree that the text was written from (`Flow/Apart.lean`), and the check of the blocks looks at the blocks that were read. So a mistake in `codegen` costs a function and is never a wrong output, both ends rest on `lower`, and what `ReactCompiler.Code.Compiled.safe` says holds of the trees of the text. `lean/Tests/Text.lean` has texts that are wrong in one place, and each is refused.

To trust here is that a block in the text does what `ReactCompiler.Blocks.remembering` says, for which one needs this of `_c`: it gives an empty cache, or the one with the same number from an earlier render of the same instance. `tests/runs/remember.js` runs components with such a `_c`, and each render has to show the same as without it.

`promoteUsedTemporaries` and `renameVariables` are parts of it, since it decides itself which values get a variable and what it's called. `pruneHoistedContexts` is, too: a place that a function needs before the declaration is only an instruction, and the declaration stays where it was.

Some of these change what a program can observe, and need a fact or stay off: `optimizePropsMethodCalls` calls a method without its receiver, `nameAnonymousFunctions` changes the `name` of a function, and `outlineFunctions` makes one function of many.

**Calls of `useMemo` and `useCallback`** (`dropManualMemoization`; `Flow/Forget.lean`, `Code/Forget.lean`). `useMemo(f, deps)` becomes `f()`, and `useCallback(f, deps)` becomes `f`. What is taken for granted for that, and what is proved, are two things:

- Taken for granted of React: it can throw away what it has for such a call. It does so for "a specific reason", and says that this "should be fine if you rely on `useMemo` solely as a performance optimization" (https://react.dev/reference/react/useMemo#caveats). `def ReactCompiler.Code.Forget.what` says which instructions these are, and what is there then: a call of what is imported from `react` under this name, or has this name and was declared by nobody; the array, when only this call gets it; and the read of `useMemo` itself.
- Proved: `theorem ReactCompiler.Graph.Forget.covers`. A program with `f()` in the place of these calls does only what the source can do when React forgets at any of them, at any time.

`theorem ReactCompiler.Code.Compiled.safe` is about the program with `f()` there (`def ReactCompiler.Code.Compiled.forgotten`), and the rules are asked of that one, too. Where no call is left out it's the source itself (`theorem ReactCompiler.Code.Compiled.forgotten_same`). For the rules, a function that is written for `useMemo` is what JSX is, and so is a call of it (`def ReactCompiler.Code.Forget.role`): it went to a hook, so nobody changes after that what it captures, or its value, and the call itself changes nothing that was there.

Who writes `useMemo` wants to keep the value. So a call is left out only in one of two cases, and stays otherwise, with the blocks around it:

- a block makes the value and depends on nothing that isn't in the array, or that is the same in every render.
- nobody can tell how often `f` runs: it calls nothing unknown, and its value is no object, or nobody gets to see it.

The original leaves out every call. Where the blocks don't keep what the call kept, it doesn't compile the component (`validatePreservedManualMemoization`). Two things are missing: the body of `f` isn't put in the place of `f()` yet, so a block depends on all of `props` where the array says `props.a`, and the call stays; and `useMemo(f)` without an array stays as it is. In the inputs of React Compiler's tests 1,614 functions have no mistake. Of the 105 calls in them that have a function and an array of simple expressions written out, 74 are left out, and one stays in each of 31 functions.

### All passes together

`def ReactCompiler.Code.compile` is the compiler between the graphs and the trees. It gets the graphs of a function and of those within it:

1. `passes` runs the passes in React Compiler's order, and keeps every version of each function on its way. `chosen` runs them with all calls of `useMemo` left out, and again with fewer of them as long as the blocks don't keep what one of them kept.
2. `remember` runs the last ones, with as many blocks as the check accepts.
3. `accept` refuses a function with a mistake (FR6), and looks at what came out. Each version has to do the same as the one before it (`def ReactCompiler.finish`), with instructions that are the same for the rules of React, and the check has to accept the blocks of the last one.

Nobody trusts the first two. When something doesn't pass, the function keeps its source, with all that is within it. So a mistake in a pass can cost a function its blocks, and nothing else.

`theorem ReactCompiler.Code.Compiled.safe` is about all of it together: a program of which each function was compiled is safe when it remembers its blocks. It asks three things of the program of the graphs and its user, with the calls of `useMemo` left out as above: in the functions that remember something it keeps the Rules of React, it does nothing of which the facts about the machine have no proof, and no object is missing in the world that it begins in. And it asks that React takes worlds for the same that nobody can tell apart. `theorem ReactCompiler.Code.Compiled.correct` asks for nothing: as long as nothing is remembered, the trees do what the graphs do. Both are one induction over the versions, `theorem ReactCompiler.Done.through`: what every single step keeps, the whole program keeps.

What it doesn't say: that a graph from `lower` does what its text does (FR3, see "From the text to a graph"), of the source and of the text that comes out. For the whole compiler (`ReactCompiler/Code/Compile.lean`) the trees here are those of the text, since that was read again. A function that wasn't compiled isn't in this program, and the machine runs its text.

What an instruction is for the rules of React is found out once for each function (`Compiled.roles`), from the names of what it calls and from what React Compiler knows of functions such as `Array.prototype.push`. The answer goes by the numbers that the variables have in the source, which no pass changes, so it's the same one for all versions. The variables of the text that comes out have numbers of their own, and an instruction there is what the one in the same place was before (`rolesAgain`). It's a part of the theorem: the rules are asked about this answer, and a wrong one makes them false.

Of 1,850 functions in the inputs of React Compiler's tests, with the 1,087 within them, one is left alone here, since it gives an argument with `...` to a hook. No version of the others is refused.

Where the order differs from the original: `propagateEarlyReturns` and the passes after it come when it is clear which blocks are remembered, and `Blocks.complete` comes last.

### From the text to a graph

TODO `theorem ReactCompiler.lower_correct` (FR3). The way there:

1. **Outside of our functions both runs are one.** A run in which our functions are text and a run in which they are graphs are two ways to fill in one run, in which a function object keeps its code to itself, and so do the execution context and the Environment Record of a call (lean-web-facts spec 025 FR2). Whatever a step does that looks at none of this, it does in both.
2. **So a graph has to stop where a step looks there,** and since it does, nobody has to believe that it never happens: what stops claims nothing. `theorem ReactCompiler.Code.goOn_machine`: where the meaning of the graphs goes on, it's the step of the machine. And `theorem ReactCompiler.Code.Setting.outside`: where it goes on, a text that has the same activations outside does the same step, asks for the same, or ends with the same value (`Setting.Beside`). What belongs to functions can be anything there. Below these activations the graph has those of its instruction (`inner`), and the text those of an expression that it evaluates. A step outside sees neither of them. Some steps do ask which algorithms are running: whether an array is being joined already, say. When only somebody below could say, the graph stops (`def ReactCompiler.Code.isSettled`). And nothing is said where JSON.parse waits below, or where one of the closest two is the operator of a script or a direct `eval` (`def ReactCompiler.Code.isCalm`). In 30,000 random functions and the scripts of `tests/runs` no graph stopped for that.
3. **Inside a function** the text and the graph run with unknowns from one place where they meet to the next: a call of somebody else's code, a question, or the end.

How often do they meet? For 76 functions, 69 of them from `tests/runs` (`control.js`, `properties.js`, `literals.js`, `calls.js`), a program listed which algorithms the text and the graph call that don't evaluate syntax, in one run each. In 52 of them all calls of the graph come in the text, too, in the same order, and the text has others between them, mostly GetValue for its variables. In the other 24 the first difference is in how a function object is made (`React.Function` has the steps of OrdinaryFunctionCreate itself), in an object, an array, a template or a pattern that is made in another order, in `delete`, or in `for`-`in`. The list compares names only, and not what the algorithms get.

How far does a text get when all that is outside of it is unknown? A program ran the same 76 functions with an unknown value for each argument and for what each algorithm outside returns or throws. Where that wasn't enough to go on, it took *undefined*, an object and a Number in turn. 44 came to their end on all ways. 12 were stopped after 3,000 pieces: 11 have a loop or a spread, and need places where the run meets itself again, and one has many `?.`. 20 stopped somewhere. By the first place where each did, 12 had got a result that can't be, such as an iterator that is *undefined*, and in 8 two unknown texts or values are compared or put together. This is an estimate: the program guesses what can be returned, and looks at the text alone.

**How far this is** (Jan 1 2027). Step 1 and 2 are proved: outside of our functions a text does what its graph does, for as many steps as the graph goes there (`Setting.outside`, `Setting.walks_beside`). Step 3 is not begun: there is no check yet, nothing says that the inside of a function does what its text does, and `lower_correct` is open. Until then that rests on tests: scripts, random functions and random components that run as text and as graphs. What follows is the plan, and nobody works on it at the moment.

**The check** (TODO). For each function that is compiled a program looks for a certificate, and a check with one theorem decides whether it's right. Whoever makes the certificate isn't trusted. Where there is a theorem for every function already, nothing is checked. A function whose check says no stays as it was.

- **Two kinds of steps.** Outside of our functions both runs go along with each other, in every program (`Setting.outside`). Inside, the text evaluates syntax, and the graph takes its instruction apart with the algorithms of `Code/Steps.lean`. There both run with unknowns (`Facts.Knowledge`) from one place where they meet to the next: a call of the same algorithm outside with the same arguments, or the end of the function.
- **The certificate** lists the places where both can be when such a call comes back: the activations of both, the variables of the graph, and the cells that only the text has, such as its Environment Records. All of these are over the same unknowns, which stand for values of the world outside. For each way that a call can end it says which place is next. A loop comes to a place that was there before.
- **One store holds both.** All cells of the graph are in the store of the text, elsewhere, and the text has some of its own. What happens outside leaves these alone, and what happens inside leaves all others alone (`Facts.Memory.kept_fills`). What only the graph makes, such as lists of operands, is garbage, and the text can be taken to have a copy of it: nobody can tell (`Facts.Memory.more`).
- **New objects** that both make inside, such as function objects, are compared cell by cell. From then on they belong to both.
- **Before that,** a step that writes what a function keeps to itself has to be refused, as one that reads it is.

**Function objects.** The text makes them with OrdinaryFunctionCreate, which reads from the syntax of the function whether it's strict and how many parameters it has. A graph has no syntax, and `React.Function` gets both as operands. The text makes more cells on the way: 29 for a function expression with a name, where the graph makes 18. TODO that the two stores are the same, but for where the cells are, for the fields that nobody may look at, and for garbage.

Does a step ever look there, in a program that somebody writes? A program went through all 2,723 algorithms and 95 closures of the standard in lean-web. 40 of them read the environment of the execution context that runs when they begin, and 318 get to one of these by calls. All of them evaluate syntax, make functions, load modules, or are `JSON.parse`, and none of that runs in an instruction of a graph. That isn't a proof: calls of closures that are values were only listed, and read by hand. In 30,000 random functions and the scripts of `tests/runs` no step looked there: they stop only at `Function.prototype.toString`, and one where the stack of execution contexts is full. TODO a theorem that says so.

## What the check of the blocks wants

For whoever chooses the blocks. `ReactCompiler.Blocks.check role guide f` gets the tree of a function with its blocks (`scope` for one that is remembered, `prunedScope` for one that was given up) and what each instruction is for React (`ReactCompiler.Rules.Role`).

`ReactCompiler.Blocks.complete role f` does the rest: it writes down what each block depends on and what it gives, and makes the smallest guide that agrees with each instruction. So a pass only has to say which instructions go together in a block.

**What an instruction is.** The role has to be right, since the rules are about it. `lake exe react-compiler-check roles <file.js>…` runs scripts, and `roles random <first> <count>` functions that are made by chance, and compares what each instruction does with what its role says: which objects it changes, and whether its value is an object. `tests/runs/roles.js` has each instruction with the operands that make a difference.

- `reads`: it looks at something: `a.b`, globals.
- `computes`: its value is no object: literals, `a + b`.
- `tells`: the same, and it runs no code for that, whatever the operands are: `typeof a`, `a === b`, `!a`.
- `makes`: it makes an object that has its operands in it: `[a]`, `{a}`. No code runs there either.
- `closes`: it makes a function.
- `shows`: it makes an element: JSX.
- `calls`: anything else. It can change all that it reaches from its operands: a call of something that is no hook, `a.b = c`, `[...a]`.
- `hook`: it calls a hook. `lends`: the hook lets anybody change what it gets, as `useRef` does.

**Code that runs although nobody calls it.** `a.b` can run a getter, `a + 1` a `valueOf`, `` `${a}` `` a `toString`, `const [x] = a` an iterator, and a Proxy has a trap for each of them. Any object can have such code, also one that the component has written down: in `const o = {}; define(o); o.a` somebody else gives `o` a getter. So the check takes `reads` and `computes` for something that can change what it reaches, as soon as that is an object of this render (`def ReactCompiler.Blocks.roleHere`). For the props, for what came from a hook, and for what went to one or into JSX it makes no difference: nobody may change that. A function that captures an object of this render counts as an object that has it in it, as with `makes`.

What is left for the rules to say about the language is small (`Rule.quiet`, `Rule.computes`, `Rule.closes`): `tells`, `makes` and `closes` change nothing that was there, the value of `computes` and `tells` is no object, and a function has in it what it captured. TODO: these are theorems about the instructions, and then they are no rules any more.

The passes that choose the blocks expect the same (`def ReactCompiler.Choose.Look.hidden`), for every operand that isn't certainly primitive. React Compiler also guesses from how a value is used: of `x + 1` that `x` is a number. These guesses don't count here (`ReactCompiler.Choose.Types.certain`).

**Regions.** Each instruction belongs to a region: the number of the scope that it is in, given up or not, and 0 when it's in none. Within a block that is remembered, one that was given up has no number of its own. Scopes have numbers from 2 on, and no two blocks that are remembered have the same one. Scopes that were given up can share a number, and are one region then.

**From some place on.** An object that went to a hook or into JSX is React's, and nobody changes it after that. So it doesn't matter any more in which region it was made, and an unknown function can have it. `complete` marks the reads where that's so (`Place.given`), and the check sees that it's right (`ReactCompiler.Blocks.saysRight`). It goes along the function with what holds there: that React has got the objects in a variable, that two variables have the same value, and that a function has the objects of a variable in it. Where ways come together, only what holds on all of them is left. A wrong mark is refused.

**What it refuses.** An object that React has got by then is no object of this render here.

- An instruction that `calls` and reaches an object of this render that another region made, or that was made in region 0. So whoever makes an object, whoever looks at it and whoever changes it have to be in the same scope, remembered or given up. `[a]` and `{ a }` can have objects of other regions in them.
- In a block: an instruction that reaches an object of a region that isn't over when the block begins.
- In a block: a hook. React knows the calls of hooks by their order, so none can be left out.
- A block in a loop, or in another block that is remembered.
- A call outside of its region that gets a function which captures an object of this render: nothing is known of what the function does to it.
- A block that depends on a path such as `props.a`. The path needs a variable that is loaded before the block, which `ReactCompiler.Choose.loadBefore` does for the first loads of a block.
- A block that writes a variable which is written elsewhere, too, when it also reads it or gives it. This is too strict where the block writes it in any case before it reads it.
- An object that a hook `lends`, when a block made it or looks at it.

What it doesn't see: the order of the instructions in a region, but for what React has got.

**What stops a run.** The rules say something of programs that do nothing of these, whatever comes from outside (FR5):

- Somebody asks for the text of a function that is compiled (`Function.prototype.toString`), since the compiler changes it.
- A step looks at what belongs to a function of the program alone: where it was made and what its code is, and for a call of it the components of its execution context and the fields of its Environment Record that have the variables (`def ReactCompiler.Code.isOwn`). In the text there are the variables of the source, in the text that comes out there are others, and in a graph there is nothing. Five algorithms do look there, and these places are named (`Code.Spot`). Before the body begins, NewFunctionEnvironment puts where the function was made into the new Environment Record, OrdinaryCallBindThis puts *this* there, [[Construct]] keeps that record for later, and OrdinaryCallEvaluateBody goes to the body. When a function is made, MakeConstructor asks whether it has any code.
- `await`, `new.target`, `import.meta`, a tagged template, `debugger`, and syntax that `lower` has no instruction for.
- A step of ECMA-262 that lean-web doesn't have, or of which lean-web-facts has no proof that it does the same wherever the objects are.
- There are as many execution contexts as the machine allows, one in another: the compiler can make that less deep.
- A step outside asks which algorithms are running, and only those below could say (`isSettled`, `isCalm`), or a function is called within JSON.parse.
- Something that belonged to a function of the program alone doesn't any more. A search through the instructions of all algorithms found only those that make a function object, an execution context or an Environment Record where it's written whose it is. That isn't a proof. The tests run `def ReactCompiler.Code.running`, which doesn't ask for this, but every so often (`Tests.lookEvery`), and at the end of each run, they look at the whole store. In 5,000 random functions and the scripts of `tests/runs` everything that belonged to a function still did, with a look after every 5,000 steps.
- Somebody uses an object that says it is *undefined* (`document.all`, Annex B.3.6).
- A variable that has no value is read, or a place is reached that can't be: `lower` makes neither.


## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem ReactCompiler.Simulates.same` and `theorem ReactCompiler.Simulates.covers` from one relation between the places of two functions, `ReactCompiler.Plan.simulates` (two functions that pass the check do the same), `theorem ReactCompiler.PruneMaybeThrows.correct`, `theorem ReactCompiler.MergeConsecutiveBlocks.correct`, `theorem ReactCompiler.EnterSSA.correct`, `theorem ReactCompiler.EliminateRedundantPhi.correct`, `theorem ReactCompiler.ConstantPropagation.correct`, `theorem ReactCompiler.DeadCodeElimination.correct`, `theorem ReactCompiler.PruneUnusedLabelsHIR.correct`, `theorem ReactCompiler.BuildReactiveScopeTerminalsHIR.correct`, `theorem ReactCompiler.BuildReactiveFunction.correct`, `theorem ReactCompiler.PruneUnusedLabels.correct`, `theorem ReactCompiler.PropagateEarlyReturns.correct`, `theorem ReactCompiler.FlattenReactiveLoopsHIR.correct`, `theorem ReactCompiler.FlattenScopesWithHooksOrUseHIR.correct`, `theorem ReactCompiler.RewriteInstructionKindsBasedOnReassignment.correct`, `theorem ReactCompiler.PruneUnusedLValues.correct`, `theorem ReactCompiler.ExtractScopeDeclarationsFromDestructuring.correct`, `theorem ReactCompiler.StabilizeBlockIds.correct`, each with a wrong version in `ReactCompiler.Flow.Wrong`; `theorem ReactCompiler.Done.correct` for all passes one after the other; `theorem ReactCompiler.Code.Setting.known_right`: what these passes know of single instructions of JavaScript is so, for `def ReactCompiler.Code.Setting.known`, with two wrong versions beside it; `theorem ReactCompiler.Graph.Forget.covers` for `dropManualMemoization`, with two programs in `ReactCompiler.Flow.Wrong` that do something else, and calls in `ReactCompiler.Code.Wrong` that only look like `useMemo`; TODO the other passes under Code | proof |
| FR2 | `def ReactCompiler.Blocks.check` is the check, and `theorem ReactCompiler.Blocks.check_sound` says that in a program that keeps the Rules of React (`ReactCompiler.Rules.Kept`) all blocks that it accepts are fine (`ReactCompiler.Blocks.Fine`); `theorem ReactCompiler.Blocks.safe`: a program whose blocks are fine is safe when it remembers them; `theorem ReactCompiler.Blocks.check_safe` is both together, for every meaning whose instructions keep to the laws of `ReactCompiler.Footing.Lawful` and whose likeness has room for garbage (`ReactCompiler.Likeness.Sweeps`); `theorem ReactCompiler.Code.Setting.footing_lawful` and `theorem ReactCompiler.Code.Setting.sweeps`: JavaScript keeps to both (see FR1 of spec 001 for what that rests on), and so does a small language (`theorem ReactCompiler.Small.footing_lawful`, `theorem ReactCompiler.Small.sweeps`), in which Lean goes through all runs of a program: twelve programs that keep all rules and come out wrong, each for another reason, one of them with a wrong mark for what React has got, and `theorem ReactCompiler.Small.Examples.Wrong.refused`: no guide makes the check accept one of them; `lean/ReactCompiler/Code/Wrong.lean` has some in JavaScript, which remember an object and run code of it in each render, in nine ways; `lake exe react-compiler-check roles` compares instructions with their roles; `tests/runs/hidden.js` renders 44 components in which code runs that nobody calls | proof, conformance |
| FR3 | `def ReactCompiler.Code.lower` makes the graph, and `def ReactCompiler.Code.codegen` the syntax tree; `lake exe react-compiler-check runs tests/runs/*.js` compares the runs of whole scripts as they are, as graphs, as the text that comes out of these, and compiled; `lake exe react-compiler-check random <first> <count>` does the same with functions that are made by chance, and what it found is in `tests/runs/found.js`; `theorem ReactCompiler.Tree.agreesApart_agrees`: a text that is read again and passes the check says the same as the tree that it was written from; `tests/runs/remember.js` renders components that remember blocks, `lake exe react-compiler-check components <first> <count>` does it with components that are made by chance and keep the Rules of React, and `lean/Tests/Text.lean` has wrong texts that are refused; `theorem ReactCompiler.Code.goOn_machine`: a step outside that goes on is the machine's own, with three things that are refused and three that aren't in `ReactCompiler.Code.Wrong.Own`; `theorem ReactCompiler.Code.Setting.outside`: outside of the functions the text does what the graph does, with a store that it isn't about, with what may not wait below, and with questions that nothing outside settles, there as well; `theorem ReactCompiler.Code.Setting.walks_beside`: the same for as many steps as the instruction goes without asking for anything; `lake exe react-compiler-check functions tests/functions/all.js` compares the function objects that text and graph make, for twelve kinds of functions, and sees each of the four fields that it leaves out; TODO `theorem ReactCompiler.lower_correct` | proof, conformance |
| FR5 | `theorem ReactCompiler.Rules.Kept.pass`, for passes whose two worlds are equal, and `theorem ReactCompiler.Rules.NeverStops.pass`: the new program doesn't stop either; `theorem ReactCompiler.Small.Examples.roles_stay` refuses somebody who takes a call for something that computes, and `theorem ReactCompiler.Small.Examples.never_stops` has a program that keeps all rules and stops, and one that goes along with it and breaks one; `theorem ReactCompiler.Agrees.keeps`: what the check accepts keeps to `ReactCompiler.Rules.pairing`, with wrong versions in `ReactCompiler.Flow.Wrong`; `theorem ReactCompiler.Code.Compiled.safe`: the rules come through all passes | proof |
| FR4 | TODO `lake exe react-compiler-check passes` (every pass of the pipeline at the pinned commit is in the list, and every pass in the list is one of the pipeline) | conformance |
| FR6 | `lake exe react-compiler-check original <directory>` compares what both compilers say of each of the original's test inputs, and the text that people see with the one beside the input | conformance |
