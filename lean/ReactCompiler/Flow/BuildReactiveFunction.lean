import ReactCompiler.Flow.Trees

/-!
# buildReactiveFunction

From the graph to the tree (`BuildReactiveFunction.ts`): the statements and expressions of the source come back, with a `break` or a `continue` where a jump doesn't go where the run would go
anyway. Every statement after which something else comes gets a label. `pruneUnusedLabels` takes away those that nobody needs.

A variable is one again, whatever versions it has in the graph. That changes nothing as long as nobody reads an older version after a newer one is written, which the check finds out.

Three things are different from the original, since a tree has a meaning here:

- In `a?.b.c` the part `a?.b` is the object of the other one directly, and not a sequence that loads it from a variable. When there is no `a`, all of it is *undefined*.
- The first part of a `for` ends with the value of its last instruction, and not with *undefined*. For `for (x of y)` and `for (x in y)` this is the value that the loop asks about.
- The run goes back to the test in a `for (x of y)`, and not to where the iterator is made.

A function for which the check says no stays a graph.
-/

namespace ReactCompiler

namespace BuildReactiveFunction

open Graph

/-- What a jump can go to: the end of something around it, or the next turn of a loop around it. Each block is the one after the whole statement. -/
inductive Target where
  | other (block : Nat)
  | switch (block : Nat)
  | loop (block next : Nat)

def Target.block : Target → Nat
  | .other b | .switch b | .loop b _ => b

/-- How a `break` to a block is written. `inner` says that there is nothing between, and `between` that there is a loop or a `switch`. -/
def breakTo (b : Nat) (inner between : Bool) : List Target → Option Tree.Target
  | [] => none
  | t :: targets =>
    if t.block = b then some (match t with
      | .loop _ _ => if between then .labeled else .unlabeled
      | _ => if inner then .implicit else .labeled)
    else breakTo b false (between || !(t matches .other _)) targets

/-- How a `continue` to a block is written, with the block after the loop. -/
def continueTo (b : Nat) (inner between : Bool) : List Target → Option (Nat × Tree.Target)
  | [] => none
  | .loop l next :: targets => if next = b then some (l, if between then .labeled else if inner then .implicit else .unlabeled) else continueTo b false true targets
  | _ :: targets => continueTo b false between targets

variable {Op Ask : Type}

structure Context (Op Ask : Type) where
  blocks : BlockMap Op Ask
  /-- Whether a variable has a name in the source. -/
  named : Nat → Bool
  /-- From the inside to the outside. -/
  targets : List Target := []
  /-- The blocks that something around writes. -/
  scheduled : List Nat := []
  /-- The blocks after a scope. A run goes there by itself. -/
  scopeEnds : List Nat := []

def Context.within (cx : Context Op Ask) (after : Option Nat) (target : Nat → Target := .other) : Context Op Ask := match after with
  | some b => { cx with targets := target b :: cx.targets, scheduled := b :: cx.scheduled }
  | none => cx

def Context.loop (cx : Context Op Ask) (after next body : Nat) : Context Op Ask :=
  { cx with targets := .loop after next :: cx.targets, scheduled := after :: next :: body :: cx.scheduled }

/-- The block after a statement, if it has to be written there. -/
def Context.after (cx : Context Op Ask) (b : Nat) : Option Nat := match cx.blocks[b]? with
  | some block => if block.last matches .unreachable || cx.scheduled.contains b then none else some b
  | none => none

/-! ## Expressions -/

/-- The value of an expression, the variable that it goes to, and the block that it ends in. -/
structure Result (Op Ask : Type) where
  id : Nat
  place : Place
  value : Tree.Value Op Ask
  block : Nat

def ofInstr (i : Instr Op) : Tree.Instr Op Ask := ⟨i.id, some i.lvalue, .action i.action, i.loc⟩

def sequence (before : List (Tree.Instr Op Ask)) (value : Tree.Value Op Ask) : Tree.Value Op Ask := if before.isEmpty then value else .sequence before value

/-- The last instruction gives the value. Mostly it copies that into a temporary variable, which isn't needed in a tree. -/
def Context.result (cx : Context Op Ask) (instrs : List (Instr Op)) (block : Nat) : Except String (Result Op Ask) := match instrs.getLast? with
  | none => throw s!"an expression without instructions in block {block}"
  | some i =>
    let (place, action) := match i.action with
      | .store _ x y => if cx.named x.decl then (i.lvalue, i.action) else (x, .load y)
      | a => (i.lvalue, a)
    return ⟨i.id, place, sequence (instrs.dropLast.map ofInstr) (.action action), block⟩

/-- The object of a part of `a?.b.c`. -/
def object (r : Result Op Ask) (loc : Loc) : Tree.Instr Op Ask := match r.value with
  | .sequence [⟨id, some x, .optional o ask i rest, loc⟩] (.action (.load y)) => if x.id = y.id then ⟨id, some r.place, .optional o ask i rest, loc⟩ else ⟨r.id, some r.place, r.value, loc⟩
  | _ => ⟨r.id, some r.place, r.value, loc⟩

mutual

/-- The value that the blocks of an expression give, from this one on. -/
def Context.value (cx : Context Op Ask) : Nat → Nat → Except String (Result Op Ask)
  | 0, _ => throw "too deep"
  | n + 1, id => do
    let some b := cx.blocks[id]? | throw s!"no block {id}"
    let instrs := b.instrs.map ofInstr
    match b.last with
    | .branch _ x _ _ _ =>
      let r ← if b.instrs.isEmpty then pure ⟨b.lastId, x, .action (.load x), id⟩ else cx.result b.instrs id
      -- the last instruction needn't be the one for the test
      return if r.place.id = x.id then r else ⟨b.lastId, x, sequence instrs (.action (.load x)), id⟩
    | .goto _ _ => cx.result b.instrs id
    | .maybeThrow next _ =>
      let atEnd := match cx.blocks[next]? with
        | some b => b.instrs.isEmpty && (b.last matches .goto ..)
        | none => false
      if atEnd then cx.result b.instrs next
      else
        let r ← cx.value n next
        return { r with value := sequence instrs r.value }
    | _ =>
      let (i, after) ← cx.compound n b.last b.lastId b.lastLoc
      match i.lvalue, cx.blocks[after]? with
      -- Nothing is done with the value.
      | some x, some ⟨_, _, _, _, [], .goto .., _, _⟩ => return ⟨i.id, x, sequence instrs i.value, after⟩
      | _, _ =>
        let r ← cx.value n after
        return { r with value := .sequence (instrs ++ [i]) r.value }

/-- An expression with a branch in it, and the block after it. -/
def Context.compound (cx : Context Op Ask) : Nat → Terminal Ask → Nat → Loc → Except String (Tree.Instr Op Ask × Nat)
  | 0, _, _, _ => throw "too deep"
  | n + 1, t, id, loc => do
    let test (b : Nat) : Except String (Result Op Ask × Ask × Nat × Nat) := do
      let r ← cx.value n b
      match (cx.blocks[r.block]?).map Block.last with
      | some (.branch ask _ yes no _) => return (r, ask, yes, no)
      | _ => throw s!"block {r.block} doesn't end in a branch"
    match t with
    | .sequence b after => do
      let r ← cx.value n b
      return (⟨id, some r.place, r.value, loc⟩, after)
    | .optional isOptional b after => do
      let (r, ask, yes, _) ← test b
      let rest ← cx.value n yes
      return (⟨id, some rest.place, .optional isOptional ask (object r loc) rest.value, loc⟩, after)
    | .logical b after => do
      let (r, ask, yes, no) ← test b
      let left ← cx.value n yes
      let right ← cx.value n no
      return (⟨id, some left.place, .logical ask (.sequence [⟨r.id, some r.place, r.value, loc⟩] left.value) right.value, loc⟩, after)
    | .ternary b after => do
      let (r, ask, yes, no) ← test b
      let yes ← cx.value n yes
      let no ← cx.value n no
      return (⟨id, some yes.place, .conditional ask r.value yes.value no.value, loc⟩, after)
    | _ => throw "a statement within an expression"

end

/-- Instructions that are needed for what they write, and then the last value. -/
def Result.written (r : Result Op Ask) (loc : Loc) : Tree.Value Op Ask := match r.value with
  | .sequence before (.action (.load x)) => .sequence (if x.id = r.place.id then before else before ++ [⟨r.id, some r.place, .action (.load x), loc⟩]) (.action (.load r.place))
  | .sequence before v => .sequence (before ++ [⟨r.id, some r.place, v, loc⟩]) (.action (.load r.place))
  | v => .sequence [⟨r.id, some r.place, v, loc⟩] (.action (.load r.place))

/-! ## Statements -/

/-- It knows which blocks are written already. -/
abbrev Build := StateT (Std.TreeSet Nat) (Except String)

/-- The test of a loop, and what it asks about it. -/
def Context.test (cx : Context Op Ask) (b : Nat) : Except String (Result Op Ask × Ask) := do
  let r ← cx.value (cx.blocks.size + 1) b
  match (cx.blocks[r.block]?).map Block.last with
  | some (.branch ask _ _ _ _) => return (r, ask)
  | _ => throw s!"block {r.block} doesn't end in a branch"

def Context.break (cx : Context Op Ask) (b id : Nat) (loc : Loc) : Build (List (Tree.Stmt Op Ask)) := match breakTo b true false cx.targets with
  | none => throw s!"nothing around ends at block {b}"
  | some how =>
    if cx.scopeEnds.contains b then if how = .implicit then return [] else throw s!"a jump out of a scope to block {b}"
    else return [.terminal (.break b how) none id loc]

mutual

/-- The statements from a block on. -/
def Context.block (cx : Context Op Ask) : Nat → Nat → Build (List (Tree.Stmt Op Ask))
  | 0, _ => throw "too deep"
  | n + 1, id => do
    let some b := cx.blocks[id]? | throw s!"no block {id}"
    if (← get).contains id then throw s!"block {id} comes twice"
    modify (·.insert id)
    return b.instrs.map (fun i => .instr (ofInstr i)) ++ (← cx.last n b.last b.lastId b.lastLoc)

/-- Those for its end. -/
def Context.last (cx : Context Op Ask) : Nat → Terminal Ask → Nat → Loc → Build (List (Tree.Stmt Op Ask))
  | 0, _, _, _ => throw "too deep"
  | n + 1, t, id, loc => do
    let fresh (cx : Context Op Ask) (b : Nat) : Build (List (Tree.Stmt Op Ask)) := if cx.scheduled.contains b then throw s!"block {b} is written elsewhere" else cx.block n b
    let rest : Option Nat → Build (List (Tree.Stmt Op Ask))
      | some b => cx.block n b
      | none => return []
    let statement (t : Tree.Terminal Op Ask) (after : Option Nat) : Build (List (Tree.Stmt Op Ask)) := return .terminal t (after.map (⟨·, false⟩)) id loc :: (← rest after)
    match t with
    | .unreachable => return []
    | .unsupported => throw "something that the compiler doesn't know"
    | .return _ x => statement (.return x) none
    | .throw x => statement (.throw x) none
    | .if ask x yes no f =>
      let after := cx.after f
      let inside := cx.within after
      let yes ← fresh inside yes
      let no ← if no = f then pure none else some <$> fresh inside no
      statement (.if ask x yes no) after
    | .branch ask x yes no _ =>
      let yes ← if cx.scheduled.contains yes then cx.break yes id loc else cx.block n yes
      let no ← fresh cx no
      statement (.if ask x yes (some no)) none
    | .switch ask x cases f =>
      let after := cx.after f
      let inside := if cx.scheduled.contains f then cx else cx.within (some f) .switch
      let (_, cases) ← cases.foldrM (init := (inside, ([] : List (Tree.Case Op Ask)))) fun c (cx, out) => do
        if c.block = f then
          -- without a test there is nothing to do for it
          return (cx, if c.test.isNone then out else ⟨c.test, [.terminal (.break f .labeled) none id loc]⟩ :: out)
        else
          let body ← fresh cx c.block
          return (cx.within (some c.block), ⟨c.test, body⟩ :: out)
      statement (.switch ask x cases) after
    | .doWhile body test f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.loop f test body
      let body ← if cx.scheduled.contains body then throw s!"block {body} is written elsewhere" else inside.block n body
      let (test, ask) ← cx.test test
      statement (.doWhile body ask test.value) after
    | .while test body f =>
      let inside := cx.loop f test body
      let (test, ask) ← cx.test test
      let body ← if cx.scheduled.contains body then throw s!"block {body} is written elsewhere" else inside.block n body
      statement (.while ask test.value body) (cx.after f)
    | .for init test update body f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.loop f (update.getD test) body
      let init ← cx.value (cx.blocks.size + 1) init
      let (test, ask) ← cx.test test
      let update ← update.mapM fun b => cx.value (cx.blocks.size + 1) b
      let body ← if cx.scheduled.contains body then throw s!"block {body} is written elsewhere" else inside.block n body
      statement (.for (init.written loc) ask test.value (update.map Result.value) body) after
    | .forOf init test body f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.loop f test body
      let init ← cx.value (cx.blocks.size + 1) init
      let (test, ask) ← cx.test test
      let body ← if cx.scheduled.contains body then throw s!"block {body} is written elsewhere" else inside.block n body
      statement (.forOf (init.written loc) ask (test.written loc) body) after
    | .forIn init body f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.loop f init body
      let (init, ask) ← cx.test init
      let body ← if cx.scheduled.contains body then throw s!"block {body} is written elsewhere" else inside.block n body
      statement (.forIn ask (init.written loc) body) after
    | .label b f =>
      let after := cx.after f
      let body ← fresh (cx.within after) b
      statement (.label body) after
    | .sequence .. | .optional .. | .ternary .. | .logical .. =>
      let (i, f) ← cx.compound (cx.blocks.size + 1) t id loc
      return .instr i :: (← rest (if cx.scheduled.contains f then none else some f))
    -- A jump to a block that nothing around writes: this is the place for it. `mergeConsecutiveBlocks` leaves none of these.
    | .goto .break b => if (breakTo b true false cx.targets).isNone && !cx.scheduled.contains b then cx.block n b else cx.break b id loc
    | .goto .continue b => match continueTo b true false cx.targets with
      | some (l, how) => statement (.continue l how) none
      | none => throw s!"nothing to continue with at block {b}"
    | .goto .try b => if cx.scheduled.contains b then return [] else cx.block n b
    | .maybeThrow next _ => if cx.scheduled.contains next then return [] else cx.block n next
    | .try b x handler f =>
      let after := cx.after f
      let inside := cx.within after
      let inside := { inside with scheduled := handler :: inside.scheduled }
      let body ← inside.block n b
      let handler ← inside.block n handler
      statement (.try body x handler) after
    | .scope s b f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.within after
      let body ← fresh { inside with scopeEnds := after.toList ++ inside.scopeEnds } b
      return .scope s body :: (← rest after)
    | .prunedScope s b f =>
      let after := if cx.scheduled.contains f then none else some f
      let inside := cx.within after
      let body ← fresh { inside with scopeEnds := after.toList ++ inside.scopeEnds } b
      return .prunedScope s body :: (← rest after)

end

end BuildReactiveFunction

open BuildReactiveFunction in
/-- One function, without the check. `named` says which variables have a name in the source. -/
def Graph.Function.buildReactiveFunction {Op Ask : Type} (named : Nat → Bool) (f : Graph.Function Op Ask) : Except String (Tree.Function Op Ask) := do
  let cx : Context Op Ask := { blocks := Graph.blockMap f.blocks, named }
  let (body, _) ← (cx.block (2 * f.blocks.length + 2) f.entry).run {}
  return { name := f.name, kind := f.kind, context := f.context, params := f.params, body, async := f.async, generator := f.generator, directives := f.directives, loc := f.loc }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

/-- `named` says for each function which variables have a name in the source. -/
def buildReactiveFunction (N : Knows M.Op M.Ask) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) : Program ((Graph.form M).either (Tree.form M)) := fun f =>
  match Graph.Function.buildReactiveFunction (named f) (P f) with
  | .ok t => if Tree.agreesWith N (P f) t then .inr t else .inl (P f)
  | .error _ => .inl (P f)

/-- spec 002 FR1 -/
theorem BuildReactiveFunction.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) :
    Correct mem L P (buildReactiveFunction N named P) := by
  refine .of_agrees hN (Graph.form_maps M) (role := fun _ => Graph.At.role fun _ => .computes) (role' := fun _ => Tree.mixed fun _ => .computes) fun f => ?_
  have itself : Agrees N (F := Graph.form M) (G := (Graph.form M).either (Tree.form M)) (Graph.At.role fun _ => .computes) (Tree.mixed fun _ => .computes) (P f) (.inl (P f)) :=
    .itself (P f).draws (P f).draws.inl ((P f).draws_roles _) (Chart.Draws.inl_roles ((P f).draws_roles _))
  unfold buildReactiveFunction
  cases Graph.Function.buildReactiveFunction (named f) (P f) with
  | error => exact itself
  | ok t =>
    by_cases h : Tree.agreesWith N (P f) t = true
    · simp only [h]; exact (Tree.agreesWith_agrees N h).inr
    · simp only [h]; exact itself

end

end ReactCompiler
