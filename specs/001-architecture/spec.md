**ID**: `001-architecture` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: lean-web (github.com/vjeux/lean-web), lean-web-facts (github.com/vjeux/lean-web-facts)

# Architecture

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

React Compiler (https://react.dev/learn/react-compiler) makes components and hooks remember values between renders. vjeux, Dec 31 2026: "implement all the proofs needed to be able to build the react compiler and all its passes in a safe way". The real one relies on the Rules of React: rendering has no side effects, props and state are never changed, the same inputs give the same output. It checks some of that by looking at the code. Here these rules are facts about the program, proved from the steps of ECMA-262, and a function whose facts can't be proved is left alone.

## Terms

- **The machine**: lean-web's, which runs the steps of ECMA-262. It is the only definition of what JavaScript does.
- **Render**: one call of a component or a hook.
- **Cache**: the array that `c(n)` of `react/compiler-runtime` returns. React keeps one for each instance of a component, and may give a new, empty one at any time.
- **Block**: a piece of a function whose results are kept in the cache. Its **dependencies** are the values that decide whether it runs again.
- **Reuse**: an object of an earlier render stands in the place of one that this render would have made.
- **The graph**: the function as blocks of instructions with jumps between them (React Compiler's HIR). **The tree**: the function as nested statements with its blocks marked (its ReactiveFunction).
- **Fact**: what holds in every run of the program, with its proof (lean-web-facts).

## Requirements

- **FR1 — Lean, on lean-web-facts.** One dependency, at a pinned commit, which brings lean-web. Everything is stated about lean-web's machine in the end. The graph and the tree have a meaning of their own, and a theorem MUST tie it to the machine at both ends of the compiler.
- **FR2 — What safe means.** `def ReactCompiler.Safe (src out : Source) : Prop` MUST say, on the machine and without mentioning the compiler: whoever calls the functions of the program, in any order, as often as they like and with any values, and whenever they throw a cache away, each run with `out` is one that `src` can have **if objects may be reused**. So what is returned, what is thrown, what changes in objects that were there before, and what is asked of the outside are the same, up to a map of addresses that can send several objects of the one run to one object of the other. Objects with the same address after that map have the same contents, and no run changes one of them afterwards.
- **FR3 — Exact.** `def ReactCompiler.Exact (src out : Source) : Prop` MUST say that nobody can tell the two apart, by comparing objects either. It follows from `Safe` where a fact says that no two objects that share an address are ever compared, used as a key of a Map or a Set, or given to somebody unknown.
- **FR4 — The main theorem.** `theorem ReactCompiler.compile_safe : ∀ src, compile src = src ∨ Safe src (compile src)`, with no other hypotheses than named ones about React itself (FR8). For each function the compiler MUST say whether its output is exact, safe, or left alone, and why.
- **FR5 — The same dependency is the same value.** A block is skipped only when each dependency is the same by SameValue. `===` says that *0* and *-0* are the same. So the output MUST compare in a way that tells them apart, unless a fact says that the value is never *-0*.
- **FR6 — What can't be seen may do anything.** A function that isn't in the input, a getter, a Proxy, a global that somebody can replace: without a fact about it, it may run any code. The compiler MUST NOT assume that a call is pure because it happens in a render.
- **FR7 — Deciding needs no proof, changing does.** Which values are worth remembering and how instructions are grouped is a question of speed: a pass that decides it is not trusted. What is decided goes through one check, whose theorem says that the blocks it accepts are safe (spec 002 FR2). A pass that changes the function MUST have a theorem that its meaning stays the same.
- **FR8 — React is React.** What the theorems need of React (each instance has a cache of its own, hooks are called in the same order, an effect runs after the commit) MUST be a named hypothesis with the sentence of React's documentation that it comes from, as lean-web does it for its own facts about React (lean-web spec 053 FR5), until React itself runs on lean-web.
- **FR9 — Every construct.** Every instruction and every terminal of the graph MUST have a meaning, or stop the compiler for this function with its name. No silent default.
- **FR10 — Measured.** The inputs of React Compiler's own test suite, at a pinned commit, MUST be run: how many functions come out exact, safe and alone, the reasons by how often they occur, and how many values are remembered compared with the real compiler. Functions that we leave alone and it compiles come first in that report.

## The layers

1. **Memory** (`lean/Facts/Memory/` in lean-web-facts): what a piece of a run reads and changes. When everything that it reads is the same, its result is the same, up to where the new objects are. What it doesn't have isn't changed. And the other half: a run goes on alike when objects that are never changed share an address, except where it compares them.
2. **Flow** (`lean/ReactCompiler/Flow/`): the graph and the tree for any kind of instruction, what they mean, and the passes that change only the control flow or the variables.
3. **Code** (`lean/ReactCompiler/Code/`): the instructions of React Compiler, what each means on the machine, from the source to the graph and from the tree to the output, and the passes that change single instructions.
4. **Blocks** (`lean/ReactCompiler/Blocks/`): effects, aliases, dependencies, the check of a block, and the theorem that a block that passes it can be skipped.
5. **The compiler** (`lean/ReactCompiler/Compile.lean`): the passes in React Compiler's order, and the main theorem.

## Rules

- No `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of. Theorems rest on `propext`, `Quot.sound` and `Classical.choice` at most.
- For every theorem that the main one rests on, an example MUST show what it refuses: a wrong version of the pass for which it could not be proved.
- The specs say what is, and change in the same commit as the code. A verification plan names the theorems.
- Every tool is a Lean program of the package. No scripts.
- The repository is public. Nothing in it names anything that isn't.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lakefile.toml` has one `require`; TODO the theorems of both ends (spec 002 FR3) | proof |
| FR2, FR3 | TODO `def ReactCompiler.Safe`, `def ReactCompiler.Exact`, `theorem ReactCompiler.Safe.exact`; the three components of the README as examples: `Zero` is refused, `Same` and `Effect` are safe and not exact | proof, unit |
| FR4 | TODO `theorem ReactCompiler.compile_safe` | proof |
| FR5 | TODO `theorem ReactCompiler.same_dependency` | proof |
| FR6, FR7, FR8 | TODO spec 002 | proof |
| FR9 | TODO the match on instructions has no default case | proof |
| FR10 | TODO `lake exe react-compiler-check fixtures` | conformance |

## Decision log

### DEC-1 — A repository of its own

vjeux, Dec 31 2026: "You can have a vjeux/lean-react-compiler mit public repo if useful". What holds in every run of a program goes to lean-web-facts, where the minifier uses it, too.

### DEC-2 — Safe allows reuse, exact doesn't

Remembering an object changes how often an effect runs that has it as a dependency. That is what the compiler is for, and no compiler that remembers objects can keep it the same. So `Safe` says exactly what may be different, an object of an earlier render in the place of a new one, and nothing else. Where nobody compares objects, the output is exact. Coordinator's decision, Dec 31 2026.
