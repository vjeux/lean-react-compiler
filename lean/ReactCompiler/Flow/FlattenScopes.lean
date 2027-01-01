import ReactCompiler.Flow.Checked

/-!
# flattenReactiveLoopsHIR, flattenScopesWithHooksOrUseHIR

Blocks that can't be remembered, and stay without a cache (`FlattenReactiveLoopsHIR.ts`, `FlattenScopesWithHooksOrUseHIR.ts`).

- One within a loop would need a cache for each turn.
- One that calls a hook can't be skipped: React has to see every hook in every render. The same goes for `use`.

What a graph does is the same with and without a block around it. So these go through the same check as all passes that change a function.
-/

namespace ReactCompiler

open Graph

/-- One function, without the check. -/
def Graph.Function.flattenReactiveLoopsHIR {Op Ask : Type} (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let (_, blocks) := f.blocks.foldl (init := (([] : List Nat), ([] : List (Block Op Ask)))) fun (loops, out) b =>
    let loops := loops.filter (· != b.id)
    match b.last with
    | .doWhile _ _ after | .while _ _ after | .for _ _ _ _ after | .forOf _ _ _ after | .forIn _ _ after => (after :: loops, b :: out)
    | .scope s body after => (loops, (if loops.isEmpty then b else { b with last := .prunedScope s body after }) :: out)
    | _ => (loops, b :: out)
  { f with blocks := blocks.reverse }

/-- One function, without the check. `isHook` says whether an instruction calls a hook, or `use`. A block that only has that one is no block any more, and `pruneUnusedLabels` takes away
what is left of it. -/
def Graph.Function.flattenScopesWithHooksOrUseHIR {Op Ask : Type} (isHook : Graph.Instr Op → Bool) (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let (_, hooks) := f.blocks.foldl (init := (([] : List (Nat × Nat)), ([] : List Nat))) fun (scopes, hooks) b =>
    let scopes := scopes.filter (·.2 != b.id)
    let (scopes, hooks) := if b.instrs.any isHook then ([], scopes.map Prod.fst ++ hooks) else (scopes, hooks)
    match b.last with
    | .scope _ _ after => ((b.id, after) :: scopes, hooks)
    | _ => (scopes, hooks)
  { f with blocks := f.blocks.map fun b => match b.last with
      | .scope s body after => if !hooks.contains b.id then b else match f.block? body with
        | some ⟨_, _, _, _, [_], .goto _ next, _, _⟩ => if next = after then { b with last := .label body after } else { b with last := .prunedScope s body after }
        | _ => { b with last := .prunedScope s body after }
      | _ => b }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

def flattenReactiveLoopsHIR (N : Knows M.Op M.Ask) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f => Graph.checked N false (P f) (Graph.Function.flattenReactiveLoopsHIR (P f))

/-- spec 002 FR1 -/
theorem FlattenReactiveLoopsHIR.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program (Graph.form M)) : Correct mem L P (flattenReactiveLoopsHIR N P) :=
  Graph.checked_correct false hN P _

def flattenScopesWithHooksOrUseHIR (N : Knows M.Op M.Ask) (isHook : M.Fn → Graph.Instr M.Op → Bool) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f =>
  Graph.checked N false (P f) (Graph.Function.flattenScopesWithHooksOrUseHIR (isHook f) (P f))

/-- spec 002 FR1 -/
theorem FlattenScopesWithHooksOrUseHIR.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (isHook : M.Fn → Graph.Instr M.Op → Bool) (P : Program (Graph.form M)) :
    Correct mem L P (flattenScopesWithHooksOrUseHIR N isHook P) := Graph.checked_correct false hN P _

end

end ReactCompiler
