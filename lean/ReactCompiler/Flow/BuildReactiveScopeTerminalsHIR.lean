import ReactCompiler.Flow.Checked

/-!
# buildReactiveScopeTerminalsHIR

The blocks that are to be remembered become a part of the graph (`BuildReactiveScopeTerminalsHIR.ts`). Until now each was a range of instructions, by their numbers. Where one begins a block
ends in a `scope`, and where it ends a block goes on with the one after it.

One thing is different from the original: an instruction within a `try` keeps its handler when its block is cut.
-/

namespace ReactCompiler

namespace BuildReactiveScopeTerminalsHIR

open Graph

variable {Op Ask : Type}

/-- What has to happen before the instruction with the number `at_`. -/
inductive Cut (Ask : Type) where
  | begins (at_ : Nat) (scope : Scope Ask) (body after : Nat)
  | ends (at_ : Nat) (after : Nat)

def Cut.at_ : Cut Ask → Nat
  | .begins n _ _ _ | .ends n _ => n

/-- All cuts in the order of the instructions, and the first number for a block that isn't used yet. Two scopes are one after the other, or one is within the other one. -/
def cuts (scopes : List (Scope Ask)) (next : Nat) : Except String (List (Cut Ask)) := do
  let sorted := (scopes.filter fun s => s.first != s.stop).mergeSort fun a b => a.first < b.first || (a.first == b.first && b.stop ≤ a.stop)
  let close (out : List (Cut Ask)) (s : Scope Ask × Nat) := Cut.ends s.1.stop s.2 :: out
  let (out, active, _) ← sorted.foldlM (init := (([] : List (Cut Ask)), ([] : List (Scope Ask × Nat)), next)) fun (out, active, next) s => do
    let over := active.takeWhile fun a => a.1.stop ≤ s.first
    let active := active.drop over.length
    if let some (a, _) := active.head? then if a.stop < s.stop then throw s!"the scopes {a.id} and {s.id} overlap"
    return (.begins s.first s next (next + 1) :: over.foldl close out, (s, next + 1) :: active, next + 2)
  return (active.foldl close out).reverse

/-- A block that is cut. What is left of it gets a new number each time. -/
structure Piece (Op Ask : Type) where
  id : Nat
  preds : List Nat
  phis : List Phi
  instrs : List (Instr Op)
  /-- Those that are done, the last one first. -/
  done : List (Block Op Ask) := []
  next : Nat

def runs (i : Instr Op) : Bool := i.action matches .op ..

def cut (b : Block Op Ask) (p : Piece Op Ask) (n : Nat) (c : Cut Ask) : Piece Op Ask :=
  let here := p.instrs.take n
  let handler := if here.any runs then b.last.handler else none
  let block (id : Nat) (preds : List Nat) (phis : List Phi) (instrs : List (Instr Op)) (last : Terminal Ask) : Block Op Ask := { id, kind := b.kind, preds, phis, instrs, last, lastId := c.at_ }
  let rest := p.instrs.drop n
  match c, handler with
  | .ends _ after, none => { p with id := after, preds := [p.id], phis := [], instrs := rest, done := block p.id p.preds p.phis here (.goto .break after) :: p.done }
  | .ends _ after, some h => { p with id := after, preds := [p.id], phis := [], instrs := rest, done := block p.id p.preds p.phis here (.maybeThrow after h) :: p.done }
  | .begins _ s body after, none => { p with id := body, preds := [p.id], phis := [], instrs := rest, done := block p.id p.preds p.phis here (.scope s body after) :: p.done }
  | .begins _ s body after, some h => { p with
      id := body, preds := [p.next], phis := [], instrs := rest, next := p.next + 1
      done := block p.next [p.id] [] [] (.scope s body after) :: block p.id p.preds p.phis here (.maybeThrow p.next h) :: p.done }

/-- The cuts for this block, which are the first ones. -/
def cutBlock (b : Block Op Ask) : Nat → Piece Op Ask → List (Cut Ask) → Piece Op Ask × List (Cut Ask)
  | 0, p, cs => (p, cs)
  | _, p, [] => (p, [])
  | n + 1, p, c :: cs =>
    let before := (p.instrs.takeWhile fun i => i.id < c.at_).length
    if before = p.instrs.length && b.lastId < c.at_ then (p, c :: cs) else cutBlock b n (cut b p before c) cs

/-- All blocks, and for each one that was cut: its parts that can throw, and its last part. -/
structure Cuts (Op Ask : Type) where
  blocks : List (Block Op Ask) := []
  left : List (Cut Ask)
  next : Nat
  parts : Std.TreeMap Nat (List Nat × Nat) := {}

def Cuts.add (s : Cuts Op Ask) (b : Block Op Ask) : Cuts Op Ask :=
  let (p, left) := cutBlock b s.left.length { id := b.id, preds := b.preds, phis := b.phis, instrs := b.instrs, next := s.next } s.left
  let last : Block Op Ask := { b with id := p.id, preds := p.preds, phis := p.phis, instrs := p.instrs }
  let thrown := (p.done.filter fun b => b.last.handler.isSome).map Block.id
  { blocks := last :: p.done ++ s.blocks, left, next := p.next, parts := if p.done.isEmpty then s.parts else s.parts.insert b.id (thrown, p.id) }

/-- A phi gets its value from the last part of a block, and one of a handler from every part that can throw. -/
def Cuts.operand (s : Cuts Op Ask) : Nat × Place → List (Nat × Place) := fun (p, x) => match s.parts[p]? with
  | some (thrown, last) => (last, x) :: thrown.map (·, x)
  | none => [(p, x)]

/-- The numbers of the instructions are other ones now. -/
def renumber (firsts : Std.TreeMap Nat Nat) (b : Block Op Ask) : Block Op Ask := match b.last with
  | .scope s body after => { b with last := .scope { s with first := b.lastId, stop := firsts.getD after b.lastId } body after }
  | .prunedScope s body after => { b with last := .prunedScope { s with first := b.lastId, stop := firsts.getD after b.lastId } body after }
  | _ => b

end BuildReactiveScopeTerminalsHIR

open BuildReactiveScopeTerminalsHIR in
/-- One function, without the check. `scopes` are its blocks that are to be remembered. -/
def Graph.Function.buildReactiveScopeTerminalsHIR {Op Ask : Type} (scopes : List (Scope Ask)) (f : Graph.Function Op Ask) : Except String (Graph.Function Op Ask) := do
  let left ← cuts scopes f.nextBlock
  let s : Cuts Op Ask := f.blocks.foldl Cuts.add { left, next := f.nextBlock + 2 * scopes.length }
  let blocks := s.blocks.reverse.map fun b => { b with phis := b.phis.map fun φ => { φ with operands := φ.operands.flatMap s.operand } }
  let f := ({ f with blocks } : Graph.Function Op Ask).reversePostorder.markPredecessors.numberInstructions
  let firsts : Std.TreeMap Nat Nat := f.blocks.foldl (fun m b => m.insert b.id ((b.instrs.head?.map Graph.Instr.id).getD b.lastId)) {}
  return { f with blocks := f.blocks.map fun b => renumber firsts { b with phis := b.phis.map fun φ => { φ with operands := φ.operands.filter fun (p, _) => b.preds.contains p } } }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

/-- `scopes` gives the blocks of each function that are to be remembered. -/
def buildReactiveScopeTerminalsHIR (N : Knows M.Op M.Ask) (scopes : M.Fn → List (Scope M.Ask)) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f =>
  Graph.checked N false (P f) (match Graph.Function.buildReactiveScopeTerminalsHIR (scopes f) (P f) with
    | .ok g => g
    | .error _ => P f)

/-- spec 002 FR1 -/
theorem BuildReactiveScopeTerminalsHIR.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (scopes : M.Fn → List (Scope M.Ask)) (P : Program (Graph.form M)) :
    Correct mem L P (buildReactiveScopeTerminalsHIR N scopes P) := Graph.checked_correct false hN P _

end

end ReactCompiler
