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

- **FR1 — One theorem for each pass that changes the function.** `theorem ReactCompiler.<Pass>.correct` MUST say, for every function that satisfies the pass's input conditions, that the two programs are the same (`ReactCompiler.Same`), and that what the new one does when objects are reused, the old one can do when objects are reused (`ReactCompiler.Covers`). Both follow from one relation between the places of the two functions (`ReactCompiler.Simulates`, or the simpler `ReactCompiler.Follows` where both run the same instructions). A pass that moves things around MAY have its result checked instead of a proof of its own: `ReactCompiler.Plan.holds` compares two functions, in either form, and says yes only when they do the same. Input conditions are checked by a function with a theorem, or proved of the pass before. When a check says no, the function is left as it was.
- **FR2 — One check for the blocks.** `def ReactCompiler.Blocks.check` MUST decide of a tree with its blocks: each block only reads its dependencies and what never changes; it changes only what it makes; what it makes is changed by nobody after the block; it calls no hook; it asks nothing of the outside; and whatever is used of it later is in the cache. `theorem ReactCompiler.Blocks.check_sound` MUST say that such a block can be skipped when its dependencies are the same. Then none of the passes that decide needs a theorem of its own.
- **FR3 — Both ends.** `theorem ReactCompiler.lower_correct` and `theorem ReactCompiler.codegen_correct` MUST tie the meaning of the graph and of the tree to the machine: for every function, or by a check that runs for each function that is compiled and has a theorem. A function that the check refuses is left alone.
- **FR4 — Order.** The compiler runs the passes in React Compiler's order, with the same options. Where a pass is left out or done in another way, this spec says why.

## The list

### Flow: control flow and variables

- changes: `pruneMaybeThrows`, `mergeConsecutiveBlocks`, `enterSSA`, `eliminateRedundantPhi`, `constantPropagation`, `deadCodeElimination`, `pruneUnusedLabelsHIR`, `buildReactiveScopeTerminalsHIR`, `buildReactiveFunction`, `pruneUnusedLabels`, `propagateEarlyReturns`
- decides: `alignMethodCallScopes`, `alignObjectMethodScopes`, `alignReactiveScopesToBlockScopesHIR`, `mergeOverlappingReactiveScopesHIR`, `flattenReactiveLoopsHIR`, `flattenScopesWithHooksOrUseHIR`
- refuses: `assertConsistentIdentifiers`, `assertTerminalSuccessorsExist`, `assertTerminalPredsExist`, `assertValidBlockNesting`, `assertWellFormedBreakTargets`, `assertScopeInstructionsWithinScopes`, `validateHooksUsage`; as advice `validateNoCapitalizedCalls`, `validateNoJSXInTryStatement`, `validateStaticComponents`

### Blocks: what changes, and what depends on what

- decides: `inferTypes`, `analyseFunctions`, `inferMutationAliasingEffects`, `inferMutationAliasingRanges`, `inferReactivePlaces`, `inferReactiveScopeVariables`, `memoizeFbtAndMacroOperandsInSameScope`, `propagateScopeDependenciesHIR`, `pruneNonEscapingScopes`, `pruneNonReactiveDependencies`, `pruneUnusedScopes`, `mergeReactiveScopesThatInvalidateTogether`, `pruneAlwaysInvalidatingScopes`
- refuses: `assertValidMutableRanges`, `validateLocalsNotReassignedAfterRender`, `validateNoRefAccessInRender`, `validateNoSetStateInRender`, `validateNoFreezingKnownMutableFunctions`; as advice `validateExhaustiveDependencies`, `validateNoDerivedComputationsInEffects`, `validateNoSetStateInEffects`

### Code: single instructions, and both ends

- changes: `lower`, `dropManualMemoization`, `inlineImmediatelyInvokedFunctionExpressions`, `optimizePropsMethodCalls`, `optimizeForSSR`, `rewriteInstructionKindsBasedOnReassignment`, `outlineJSX`, `nameAnonymousFunctions`, `outlineFunctions`, `pruneUnusedLValues`, `promoteUsedTemporaries`, `extractScopeDeclarationsFromDestructuring`, `stabilizeBlockIds`, `renameVariables`, `pruneHoistedContexts`, `codegenFunction`
- refuses: `validateContextVariableLValues`, `validateUseMemo`, `validatePreservedManualMemoization`; only for tests `validateSourceLocations`

`lower` makes the same blocks as React Compiler's `BuildHIR.ts`. Where the instructions there come in another order than JavaScript runs them, or do something else, these are different:

- `a.b = c`: `a` is evaluated before `c`, not after it.
- `o[k] += c` and `o[k]++`: one instruction reads the property and gives the key (`loadForUpdate`), so that `k` becomes text once, and only after `o` was looked at.
- `o.k++`: an instruction of its own makes a Number or a BigInt of the old value (`update`). React Compiler adds 1 with `+`, which makes `"31"` of `"3"`.
- `{ ...a, b: f() }`: the properties of `a` are copied before `f` is called (`extend`). There, one instruction makes the whole object when all values are there. In `{ [k]: f() }` the key becomes one before `f` is called (`toKey`), and in a template each value becomes text before the next one is evaluated (`toText`).
- `{ a: { b }, c } = o`: `o.c` is read after `b`. The same goes for a part that is written to a variable which somebody else can see, for a default that does something or reads a variable that a later part writes, and for a variable that is written twice.
- `a?.b.c`: only the part with the question mark can end the chain.

These can't be written in the right order yet, and the function is left alone: an array pattern with a part that somebody can see before the next one is there, something that does anything after a spread among arguments or elements, and a `case` that isn't a plain value. A variable that could be read before it's declared is a mistake in most programs, and a graph has no meaning for it. So a function with one is left alone, and so is one with a parameter that a parameter before it uses. A `for (x of xs)` is left alone, too: when it's left early, by a `break` or since something was thrown, its iterator has to be closed, and a tree can't say that yet. The others that are left alone: functions that are `async` or generators, `this`, `arguments`, a direct call of `eval`, classes, getters and setters in a literal, `finally`, a `throw` within `try`, tagged templates, `import.meta`, `new.target`, patterns with computed names, a function that captures the variable of a `for`, a function expression that uses its own name, and function declarations within a block of sloppy code.

`codegenFunction` makes a syntax tree again, which lean-web-facts prints. It can take any tree, so that a program can go through both ends without a pass in between:

- A value that is used once stands where it's used, as long as everything still happens in the same order. So `o.m(f(x))` comes back as it was. What is done between two operands for its effect alone goes before a comma. All other values get a variable.
- `o.m(a)`, `o.k += a`, `o[k]++` and `o.k ??= a` are several instructions, and become one expression again. Where something came between them that can't stand there, the function is left alone.
- A variable that is used outside of the block that declares it is declared further out.
- A function keeps its `name`, where another name for its variable would change it: `{ f: () => x }["f"]`.
- Some instructions have no text yet: those of an iterator, and blocks that are remembered.

`promoteUsedTemporaries` and `renameVariables` are parts of it, since it decides itself which values get a variable and what it's called. `pruneHoistedContexts` is, too: a place that a function needs before the declaration is only an instruction, and the declaration stays where it was.

Some of these change what a program can observe, and need a fact or stay off: `optimizePropsMethodCalls` calls a method without its receiver, `nameAnonymousFunctions` changes the `name` of a function, `outlineFunctions` makes one function of many, and `dropManualMemoization` drops a guarantee that somebody asked for.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem ReactCompiler.Simulates.same` and `theorem ReactCompiler.Simulates.covers` from one relation between the places of two functions, `ReactCompiler.Plan.simulates` (two functions that pass the check do the same), `theorem ReactCompiler.Follows.same` and `theorem ReactCompiler.Follows.covers` for passes that are proved by hand; TODO one theorem for each pass under "changes" | proof |
| FR2 | `theorem ReactCompiler.Blocks.safe`: a tree whose blocks are fine (`ReactCompiler.Blocks.Fine`) is safe when it remembers them, for every meaning whose instructions keep to the laws of `ReactCompiler.Footing.Lawful` and whose likeness has room for garbage (`ReactCompiler.Likeness.Sweeps`); `theorem ReactCompiler.Code.Setting.footing_lawful` and `theorem ReactCompiler.Code.Setting.sweeps`: JavaScript keeps to both (see FR1 of spec 001 for what that rests on); TODO `theorem ReactCompiler.Blocks.check_sound` (what the check accepts is fine) | proof |
| FR3 | `def ReactCompiler.Code.lower` makes the graph, and `def ReactCompiler.Code.codegen` the syntax tree; `lake exe react-compiler-check runs tests/runs/*.js` compares the runs of whole scripts as they are, as graphs, and as the text that comes out of these; `lake exe react-compiler-check random <first> <count>` does the same with functions that are made by chance, and what it found is in `tests/runs/found.js`; TODO `theorem ReactCompiler.lower_correct`, `theorem ReactCompiler.codegen_correct` | proof, conformance |
| FR4 | TODO `lake exe react-compiler-check passes` (every pass of the pipeline at the pinned commit is in the list, and every pass in the list is one of the pipeline) | conformance |
