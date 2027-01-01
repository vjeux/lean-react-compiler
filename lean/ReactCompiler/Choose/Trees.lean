import ReactCompiler.Choose.Look
import ReactCompiler.Flow.Tree

/-!
# Going through a tree

In the order of React Compiler's visitors: from the first statement to the last one, with all that is within a statement before what comes after it.
-/

namespace ReactCompiler.Choose

open Tree (Stmt Terminal Value)

variable {Op Ask : Type}

/-- What an instruction of a tree is, unless it has one of the compound values. -/
def Context.lookAt (C : Context Op Ask) (i : Tree.Instr Op Ask) : Option Look := match i.value with
  | .action a => some (C.look { id := i.id, lvalue := i.lvalue.getD default, action := a, loc := i.loc })
  | _ => none

/-- What is within a statement. `value` and `place` are for what it reads, and `block` gives other statements for a block. -/
def inside {m : Type → Type} [Monad m] (value : Value Op Ask → m Unit) (place : Place → m Unit) (block : List (Stmt Op Ask) → m (List (Stmt Op Ask))) : Terminal Op Ask → m (Terminal Op Ask)
  | .return x => do
    place x
    return .return x
  | .throw x => do
    place x
    return .throw x
  | .for init ask test update body => do
    value init
    value test
    let body ← block body
    update.forM value
    return .for init ask test update body
  | .forOf init ask test body => do
    value init
    value test
    return .forOf init ask test (← block body)
  | .forIn ask init body => do
    value init
    return .forIn ask init (← block body)
  | .doWhile body ask test => do
    let body ← block body
    value test
    return .doWhile body ask test
  | .while ask test body => do
    value test
    return .while ask test (← block body)
  | .if ask x yes no => do
    place x
    let yes ← block yes
    return .if ask x yes (← no.mapM block)
  | .switch ask x cases => do
    place x
    return .switch ask x (← cases.mapM fun c => do
      c.test.forM place
      return { c with body := ← block c.body })
  | .label body => return .label (← block body)
  | .try body x handler => do
    let body ← block body
    x.forM place
    return .try body x (← block handler)
  | t => return t

/-- The instructions within a value, each after those within it. -/
partial def instrs : Value Op Ask → List (Tree.Instr Op Ask)
  | .action _ => []
  | .logical _ l r => instrs l ++ instrs r
  | .conditional _ t y n => instrs t ++ instrs y ++ instrs n
  | .sequence is v => is.flatMap (fun i => instrs i.value ++ [i]) ++ instrs v
  | .optional _ _ i v => instrs i.value ++ [i] ++ instrs v

/-- With `prunedScope` for some of the scopes: those are given up, and nobody asks any more what they make. -/
partial def giveUp (p : Scope Ask → Bool) (ss : List (Stmt Op Ask)) : List (Stmt Op Ask) := ss.map fun
  | .scope s body => if p s then .prunedScope { s with declarations := [], reassignments := [] } (giveUp p body) else .scope s (giveUp p body)
  | .prunedScope s body => .prunedScope s (giveUp p body)
  | .terminal t l n loc => .terminal (Id.run (inside (fun _ => pure ()) (fun _ => pure ()) (fun b => pure (giveUp p b)) t)) l n loc
  | s => s

/-- Without the scopes that were given up within others. Their instructions belong to the scope around them. `alsoGiven` says that this goes for those within scopes that were given up, too. -/
partial def dissolve (alsoGiven within : Bool) (ss : List (Stmt Op Ask)) : List (Stmt Op Ask) := ss.flatMap fun
  | .scope s body => [.scope s (dissolve alsoGiven true body)]
  | .prunedScope s body => if within then dissolve alsoGiven true body else [.prunedScope s (dissolve alsoGiven alsoGiven body)]
  | .terminal t l n loc => [.terminal (Id.run (inside (fun _ => pure ()) (fun _ => pure ()) (fun b => pure (dissolve alsoGiven within b)) t)) l n loc]
  | s => [s]

/-- All scopes of a tree, also those that were given up. -/
partial def scopesIn (ss : List (Stmt Op Ask)) : List (Scope Ask) := ss.flatMap fun
  | .scope s body | .prunedScope s body => s :: scopesIn body
  | .terminal t _ _ _ => ((inside (fun _ => pure ()) (fun _ => pure ()) (fun b => do
      modify (· ++ scopesIn b)
      return b) t : StateM (List (Scope Ask)) _).run []).2
  | _ => []

end ReactCompiler.Choose
