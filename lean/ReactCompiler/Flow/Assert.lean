import ReactCompiler.Flow.Scopes
import ReactCompiler.Flow.Trees

/-!
# What is right of every graph and every tree

The compiler looks at these between its passes, to find its own mistakes: `assertConsistentIdentifiers`, `assertTerminalSuccessorsExist`, `assertTerminalPredsExist`,
`assertValidBlockNesting` for a graph, and `assertWellFormedBreakTargets`, `assertScopeInstructionsWithinScopes` for a tree. A function for which one of them says no is left alone.

No theorem needs them. What a pass makes has its own check, which says no to a graph that does something else, for whatever reason.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

/-- An error, unless it's so. -/
def expect (so : Bool) (why : String) : Except String Unit := if so then .ok () else .error why

variable {Op Ask : Type}

namespace Graph.Function

/-- The result of each instruction goes into a temporary variable of its own, and each variable is a version of one variable of the source. `named` says which variables have a name in the
source, by `Place.decl`. -/
def assertConsistentIdentifiers (named : Nat → Bool) (f : Function Op Ask) : Except String Unit := do
  let places := f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.place :: φ.operands.map Prod.snd) ++ b.instrs.flatMap (fun i => i.writes ++ i.action.reads) ++ b.last.variables
  discard <| places.foldlM (init := ({} : TreeMap Nat Nat)) fun decls x => do
    expect (decls.getD x.id x.decl = x.decl) s!"{x.id} is a version of two variables"
    return decls.insert x.id x.decl
  discard <| (f.blocks.flatMap Block.instrs).foldlM (init := ({} : TreeSet Nat)) fun seen i => do
    expect (!named i.lvalue.decl) s!"the result of instruction {i.id} goes into a variable of the source"
    expect (!seen.contains i.lvalue.id) s!"{i.lvalue.id} is the result of two instructions"
    return seen.insert i.lvalue.id

def assertTerminalSuccessorsExist (f : Function Op Ask) : Except String Unit :=
  let blocks := blockMap f.blocks
  f.blocks.forM fun b => b.last.blocks.forM fun n => expect (blocks.contains n) s!"there is no block {n}, to which block {b.id} goes"

def assertTerminalPredsExist (f : Function Op Ask) : Except String Unit :=
  let blocks := blockMap f.blocks
  f.blocks.forM fun b => b.preds.forM fun n => match blocks[n]? with
    | some p => expect (p.last.successors.contains b.id) s!"block {n} doesn't go to block {b.id}"
    | none => throw s!"there is no block {n}, which should go to block {b.id}"

end Graph.Function

/-- Of two ranges one is within the other one, or they have nothing in common. -/
def Range.assertNested (ranges : List Range) : Except String Unit :=
  let sorted := ranges.mergeSort fun a b => a.first < b.first || (a.first == b.first && b.stop ≤ a.stop)
  discard <| sorted.foldlM (init := ([] : List Range)) fun around r => do
    let around := around.dropWhile fun a => a.stop ≤ r.first
    match around with
    | a :: _ => expect (r.stop ≤ a.stop) s!"{a.first}:{a.stop} and {r.first}:{r.stop} overlap"
    | [] => pure ()
    return r :: around

/-- Statements and scopes are nested. -/
def Graph.Function.assertValidBlockNesting (s : Scopes) (f : Graph.Function Op Ask) : Except String Unit :=
  let blocks := Graph.blockMap f.blocks
  Range.assertNested ((s.list f).map (fun c => ⟨c.first, c.stop⟩) ++ f.blocks.filterMap fun b => do
    let after ← blocks[← b.last.fallthrough]?
    return ⟨b.lastId, after.first⟩)

/-- What the compiler takes for granted of every graph. -/
def Graph.Function.isWellFormed (named : Nat → Bool) (f : Graph.Function Op Ask) : Bool :=
  (f.assertConsistentIdentifiers named).isOk && f.assertTerminalSuccessorsExist.isOk && f.assertTerminalPredsExist.isOk

/-! ## Trees -/

namespace Tree

mutual

/-- Every `break` and `continue` with a label is within the statement that has it. `around` are the labels there. -/
def Stmt.targets (around : List Nat) : Stmt Op Ask → Except String Unit
  | .instr _ => .ok ()
  | .terminal t l _ _ => t.targets (match l with
      | some l => if l.implicit then around else l.id :: around
      | none => around)
  | .scope s body => Stmt.allTargets ((s.earlyReturn.map EarlyReturn.label).toList ++ around) body
  | .prunedScope _ body => Stmt.allTargets around body

def Stmt.allTargets (around : List Nat) : List (Stmt Op Ask) → Except String Unit
  | [] => .ok ()
  | s :: ss => do s.targets around; Stmt.allTargets around ss

def Terminal.targets (around : List Nat) : Terminal Op Ask → Except String Unit
  | .break n how | .continue n how => expect (how != .labeled || around.contains n) s!"there is no statement with the label {n}"
  | .return _ | .throw _ => .ok ()
  | .switch _ _ cs => Case.allTargets around cs
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => Stmt.allTargets around b
  | .if _ _ y n => do Stmt.allTargets around y; Stmt.someTargets around n
  | .try b _ h => do Stmt.allTargets around b; Stmt.allTargets around h

def Stmt.someTargets (around : List Nat) : Option (List (Stmt Op Ask)) → Except String Unit
  | some b => Stmt.allTargets around b
  | none => .ok ()

def Case.allTargets (around : List Nat) : List (Case Op Ask) → Except String Unit
  | [] => .ok ()
  | ⟨_, b⟩ :: cs => do Stmt.allTargets around b; Case.allTargets around cs

end

def Function.assertWellFormedBreakTargets (f : Function Op Ask) : Except String Unit := Stmt.allTargets [] f.body

mutual

/-- The variables that are read, each with the number of the instruction that reads it. -/
def Value.uses (n : Nat) : Value Op Ask → List (Nat × Place)
  | .action a => a.reads.map (n, ·)
  | .logical _ l r => l.uses n ++ r.uses n
  | .conditional _ t y e => t.uses n ++ y.uses n ++ e.uses n
  | .sequence is v => Instr.allUses is ++ v.uses n
  | .optional _ _ i r => i.uses ++ r.uses n

def Instr.uses : Instr Op Ask → List (Nat × Place)
  | ⟨n, _, v, _⟩ => v.uses n

def Instr.allUses : List (Instr Op Ask) → List (Nat × Place)
  | [] => []
  | i :: is => i.uses ++ Instr.allUses is

end

mutual

/-- All scopes that are blocks. -/
def Stmt.scopes : Stmt Op Ask → List Nat
  | .instr _ => []
  | .terminal t _ _ _ => t.scopes
  | .scope s body => s.id :: Stmt.allScopes body
  | .prunedScope _ body => Stmt.allScopes body

def Stmt.allScopes : List (Stmt Op Ask) → List Nat
  | [] => []
  | s :: ss => s.scopes ++ Stmt.allScopes ss

def Terminal.scopes : Terminal Op Ask → List Nat
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cs => Case.allScopes cs
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => Stmt.allScopes b
  | .if _ _ y n => Stmt.allScopes y ++ Stmt.someScopes n
  | .try b _ h => Stmt.allScopes b ++ Stmt.allScopes h

def Stmt.someScopes : Option (List (Stmt Op Ask)) → List Nat
  | some b => Stmt.allScopes b
  | none => []

def Case.allScopes : List (Case Op Ask) → List Nat
  | [] => []
  | ⟨_, b⟩ :: cs => Stmt.allScopes b ++ Case.allScopes cs

end

section
-- `bad around n x` says what is wrong with reading a variable at the instruction `n`, within the scopes `around`.
variable (bad : List Nat → Nat → Place → Option String)

def check (around : List Nat) (uses : List (Nat × Place)) : Except String Unit := uses.forM fun (n, x) => match bad around n x with
  | some why => throw why
  | none => return

mutual

def Stmt.within (around : List Nat) : Stmt Op Ask → Except String Unit
  | .instr i => check bad around i.uses
  | .terminal t _ n _ => t.within around n
  | .scope s body => Stmt.allWithin (s.id :: around) body
  | .prunedScope _ body => Stmt.allWithin around body

def Stmt.allWithin (around : List Nat) : List (Stmt Op Ask) → Except String Unit
  | [] => .ok ()
  | s :: ss => do s.within around; Stmt.allWithin around ss

def Terminal.within (around : List Nat) (n : Nat) : Terminal Op Ask → Except String Unit
  | .break _ _ | .continue _ _ => .ok ()
  | .return x | .throw x => check bad around [(n, x)]
  | .switch _ x cs => do check bad around [(n, x)]; Case.allWithin around n cs
  | .doWhile b _ t | .while _ t b => do check bad around (t.uses n); Stmt.allWithin around b
  | .for i _ t u b => do
    check bad around (i.uses n ++ t.uses n ++ match u with
      | some u => u.uses n
      | none => [])
    Stmt.allWithin around b
  | .forOf i _ t b => do check bad around (i.uses n ++ t.uses n); Stmt.allWithin around b
  | .forIn _ i b => do check bad around (i.uses n); Stmt.allWithin around b
  | .if _ x y e => do check bad around [(n, x)]; Stmt.allWithin around y; Stmt.someWithin around e
  | .label b => Stmt.allWithin around b
  | .try b _ h => do Stmt.allWithin around b; Stmt.allWithin around h

def Stmt.someWithin (around : List Nat) : Option (List (Stmt Op Ask)) → Except String Unit
  | some b => Stmt.allWithin around b
  | none => .ok ()

def Case.allWithin (around : List Nat) (n : Nat) : List (Case Op Ask) → Except String Unit
  | [] => .ok ()
  | ⟨x, b⟩ :: cs => do check bad around (x.toList.map (n, ·)); Stmt.allWithin around b; Case.allWithin around n cs

end

end

/-- What the compiler takes for granted of every tree. -/
def Function.isWellFormed (f : Function Op Ask) : Bool := f.assertWellFormedBreakTargets.isOk

/-- While a scope goes on, what is in it is only used within its block, if it has become one. -/
def Function.assertScopeInstructionsWithinScopes (s : Scopes) (f : Function Op Ask) : Except String Unit :=
  let blocks := TreeSet.ofList (Stmt.allScopes f.body)
  Stmt.allWithin (fun around n x => match s.at? n x.id with
    | some c => if blocks.contains c && !around.contains c then some s!"instruction {n} uses {x.id} of scope {c}, which is over" else none
    | none => none) [] f.body

end Tree

end ReactCompiler
