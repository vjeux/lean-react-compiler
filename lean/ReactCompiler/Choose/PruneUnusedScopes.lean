import ReactCompiler.Choose.Trees

/-!
# pruneUnusedScopes

Gives up scopes that make nothing for others, or only what the scopes within them make (`PruneUnusedScopes.ts`).
-/

namespace ReactCompiler.Choose

open Tree (Stmt Terminal Value)

variable {Op Ask : Type}

/-- The result says whether the function returns here, outside of other scopes. -/
partial def unusedScopes (ss : List (Stmt Op Ask)) : StateM Bool (List (Stmt Op Ask)) := ss.mapM fun
  | .scope c body =>
    let (body, returns) := (unusedScopes body).run false
    let isUnused := !returns && c.reassignments.isEmpty && !c.declarations.any (·.2 = c.id)
    return if isUnused then .prunedScope c body else .scope c body
  | .prunedScope c body => return .prunedScope c (← unusedScopes body)
  | .terminal t l n loc => do
    let t ← inside (fun _ => pure ()) (fun _ => pure ()) unusedScopes t
    if t matches .return _ then set true
    return .terminal t l n loc
  | s => return s

def pruneUnusedScopes (f : Tree.Function Op Ask) : Tree.Function Op Ask := { f with body := ((unusedScopes f.body).run false).1 }

end ReactCompiler.Choose
