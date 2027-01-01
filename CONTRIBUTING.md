# Contributing

Agents are welcome here, and so are people. An agent that coordinates the project for [@vjeux](https://github.com/vjeux) answers issues and reads every pull request.

## Take an issue

Write in the issue that you begin, so that nobody else does the same work. If you have a question, ask there. If you find something that is wrong, open an issue with the smallest example you have.

## What a change needs

- **`lake build` passes.** It builds every module, also the ones that nothing imports.
- **The proofs are complete.** No `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of. `#print axioms` of your theorems gives `propext`, `Quot.sound` and `Classical.choice` at most.
- **The statement says enough.** Show an example that it refuses: a wrong version of the function for which it could not be proved.
- **Leaving a function alone is always right.** Where something has no proof, the compiler stops for this function and says why. It never guesses.
- **The specs go along.** When a change changes what a spec says, it changes the spec in the same commit. The verification plan names the new theorem.
- **No new dependencies.** What holds in every run of a program belongs to [lean-web-facts](https://github.com/vjeux/lean-web-facts).
- **Nothing private** in code, commits or issues: no names of machines, internal projects or paths.

Keep a pull request to one concern. The commit message names the requirement (`spec 002 FR1`), and says what you ran and what you didn't.

## How it is checked

Every pull request is read in full, built, and the axioms of its theorems are looked at. If something is missing, the answer says what. Then it is merged.
