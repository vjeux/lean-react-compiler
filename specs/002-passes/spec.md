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

Some of these change what a program can observe, and need a fact or stay off: `optimizePropsMethodCalls` calls a method without its receiver, `nameAnonymousFunctions` changes the `name` of a function, `outlineFunctions` makes one function of many, and `dropManualMemoization` drops a guarantee that somebody asked for.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem ReactCompiler.Simulates.same` and `theorem ReactCompiler.Simulates.covers` from one relation between the places of two functions, `ReactCompiler.Plan.simulates` (two functions that pass the check do the same), `theorem ReactCompiler.Follows.same` and `theorem ReactCompiler.Follows.covers` for passes that are proved by hand; TODO one theorem for each pass under "changes" | proof |
| FR2 | `theorem ReactCompiler.Blocks.safe`: a tree whose blocks are fine (`ReactCompiler.Blocks.Fine`) is safe when it remembers them, for every meaning whose instructions keep to the laws of `ReactCompiler.Footing.Lawful`; TODO `theorem ReactCompiler.Blocks.check_sound` (what the check accepts is fine), and that JavaScript keeps to the laws | proof |
| FR3 | `def ReactCompiler.Code.lower` makes the graph; `lake exe react-compiler-check runs tests/runs/*.js` compares its runs with those of the source; TODO `theorem ReactCompiler.lower_correct`, `theorem ReactCompiler.codegen_correct` | proof, conformance |
| FR4 | TODO `lake exe react-compiler-check passes` (every pass of the pipeline at the pinned commit is in the list, and every pass in the list is one of the pipeline) | conformance |
