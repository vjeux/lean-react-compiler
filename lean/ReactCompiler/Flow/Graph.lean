import ReactCompiler.Core

/-!
# The graph: a function as blocks with jumps between them

This is React Compiler's HIR (`HIR.ts`), for any kind of instruction. A block has instructions, which run one after the other, and a terminal, which says where it goes on. The terminals
also keep the structure of the source: where an `if` or a loop ends. That means nothing for a run, and is there for the way back to a tree.

It is plain data. Whoever builds it may build nonsense: a run stops there, and nothing is claimed of it.

Three things are different from `HIR.ts`, since a graph has a meaning here:

- A branch says what it asks of its value. In `HIR.ts` that follows from the terminal around it: `a && b`, `a ?? b` and `a?.b` all end in the same kind of branch.
- A `maybeThrow` says where the value that was thrown goes, and not only its `try`.
- A nested function is a function of the program like all others. The instruction that makes it has the variables that it captures as its operands, and they come first when it's called.
-/

namespace ReactCompiler

/-- Where something is in the source, for messages. -/
structure Loc where
  start : Nat := 0
  stop : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- What happens to a value where it is used. The passes that decide write it down, and it has no meaning. -/
inductive Effect where
  | unknown | freeze | read | capture | mutateIteratorMaybe | mutateMaybe | mutate | store
deriving DecidableEq, Repr, Inhabited

/-- A variable where it is used. Variables are numbers. `id` is its version and `decl` the variable of the source that it's a version of: the same until every version gets a number of
its own (static single assignment), and always for a temporary. -/
structure Place where
  id : Nat
  decl : Nat := id
  effect : Effect := .unknown
  /-- Whether the value can be another one in another render. Written down by the passes that decide. -/
  reactive : Bool := false
  /-- Where it's read: React has got all objects in it by now that this render has made. Written down for the check of the blocks, which sees whether it's so. -/
  given : Bool := false
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- How a variable is written: with its declaration, or later. -/
inductive Kind where
  | const | let | reassign | catch | hoistedConst | hoistedLet | hoistedFunction | function
deriving DecidableEq, Repr, Inhabited

/-- What an instruction does, and with which variables. -/
inductive Action (Op : Type) where
  /-- The value of a variable (`LoadLocal`). -/
  | load (source : Place)
  /-- Writes a variable, and has the same value (`StoreLocal`). -/
  | store (kind : Kind) (target source : Place)
  /-- Declares a variable, which is *undefined* then (`DeclareLocal`). -/
  | declare (kind : Kind) (target : Place)
  /-- All others, whose meaning is in `Meaning`. An instruction that writes variables beside the one for its result (`Destructure`, `x++`) has them in `targets`. -/
  | op (op : Op) (args : List Place) (kind : Kind := .reassign) (targets : List Place := [])
deriving DecidableEq, Repr, Inhabited

namespace Graph

/-- `id` is the number of the instruction in the function, in the order of its blocks. What the passes say about when a value changes is in these numbers. -/
structure Instr (Op : Type) where
  id : Nat := 0
  lvalue : Place
  action : Action Op
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- A variable whose value depends on where the run comes from. -/
structure Phi where
  place : Place
  /-- For each block that comes before: the variable that it takes the value from. -/
  operands : List (Nat × Place)
deriving DecidableEq, Repr, Inhabited

end Graph

inductive Property where
  | name (name : String)
  | index (index : Nat)
deriving DecidableEq, Repr, Inhabited

/-- One of the properties on the way to a dependency: `.name`, or `?.name`. -/
structure PathStep where
  property : Property
  optional : Bool := false
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- What decides whether a block that is remembered runs again: a variable, or something that one gets from it. -/
structure Dependency where
  place : Place
  path : List PathStep := []
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- How a function returns from within a block that is remembered: the block writes `value`, and after it the function returns that if the answer for `test` is yes. In React Compiler the two
are the same variable, and the question is whether it isn't a certain symbol. `label` is what the block leaves for that. -/
structure EarlyReturn (Ask : Type) where
  ask : Ask
  test : Place
  value : Place
  label : Nat
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- A block whose results are remembered (`ReactiveScope`). -/
structure Scope (Ask : Type) where
  id : Nat
  /-- The instructions that it has: from the first one up to the second one, which is no part of it any more. -/
  first : Nat := 0
  stop : Nat := 0
  dependencies : List Dependency := []
  /-- The variables that it makes and that are used after it, each with the block that declares it. -/
  declarations : List (Place × Nat) := []
  /-- The variables of others that it writes. -/
  reassignments : List Place := []
  earlyReturn : Option (EarlyReturn Ask) := none
  /-- The blocks that were merged into this one. -/
  merged : List Nat := []
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

namespace Graph

/-- Why a `goto` is there. -/
inductive Goto where
  | break | continue | try
deriving DecidableEq, Repr, Inhabited

/-- How a `return` was written: not at all, as the body of an arrow function, or with *return*. -/
inductive Return where
  | void | implicit | explicit
deriving DecidableEq, Repr, Inhabited

/-- `block` is where it goes when `test` is the value of the `switch`. Without a `test` it's the default. -/
structure Case where
  test : Option Place
  block : Nat
deriving DecidableEq, Repr, Inhabited

/-- Where a run goes on when an instruction throws, and the variable for what was thrown. -/
structure Handler where
  block : Nat
  binding : Option Place := none
deriving DecidableEq, Repr, Inhabited

/-- How a block ends. Blocks are numbers. `fallthrough` is the block after the whole statement or expression. -/
inductive Terminal (Ask : Type) where
  /-- Something that the compiler doesn't know. -/
  | unsupported
  /-- No run comes here. -/
  | unreachable
  | throw (value : Place)
  | return (how : Return) (value : Place)
  | goto (why : Goto) (block : Nat)
  /-- `if`: to `yes` when the answer for the value is yes. -/
  | if (ask : Ask) (test : Place) (yes no fallthrough : Nat)
  /-- The same within an expression or at the top of a loop. -/
  | branch (ask : Ask) (test : Place) (yes no fallthrough : Nat)
  /-- `ask` is about two values, that of `test` and that of the case. -/
  | switch (ask : Ask) (test : Place) (cases : List Case) (fallthrough : Nat)
  | doWhile (loop test fallthrough : Nat)
  | while (test loop fallthrough : Nat)
  | for (init test : Nat) (update : Option Nat) (loop fallthrough : Nat)
  | forOf (init test loop fallthrough : Nat)
  | forIn (init loop fallthrough : Nat)
  /-- `a && b`, `a || b`, `a ?? b`. The branch at the end of `test` says which. It goes to `yes` when the value is that of `a`. -/
  | logical (test fallthrough : Nat)
  /-- `a ? b : c` -/
  | ternary (test fallthrough : Nat)
  /-- A part of `a?.b.c`, where `optional` says whether it has the question mark. The branch at the end of `test` goes to `no` when the whole is *undefined*. -/
  | optional (optional : Bool) (test fallthrough : Nat)
  | label (block fallthrough : Nat)
  /-- `a, b` -/
  | sequence (block fallthrough : Nat)
  /-- Goes on with the next block. When an instruction of this block throws, it goes to the handler. -/
  | maybeThrow (continuation : Nat) (handler : Option Handler)
  | try (block : Nat) (binding : Option Place) (handler fallthrough : Nat)
  /-- A block that is remembered. Here it runs every time. -/
  | scope (scope : Scope Ask) (block fallthrough : Nat)
  /-- One that was given up. -/
  | prunedScope (scope : Scope Ask) (block fallthrough : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What a block is a part of: a statement (`block`, `catch`) or an expression. -/
inductive BlockKind where
  | block | value | loop | sequence | catch
deriving DecidableEq, Repr, Inhabited

structure Block (Op Ask : Type) where
  id : Nat
  kind : BlockKind := .block
  /-- The blocks that go to this one. It follows from the others, and is there for the passes. -/
  preds : List Nat := []
  /-- They all get their values at once, when a run comes in. -/
  phis : List Phi := []
  instrs : List (Instr Op)
  last : Terminal Ask
  /-- The number of the terminal, as those of the instructions. -/
  lastId : Nat := 0
  lastLoc : Loc := {}
deriving DecidableEq, Repr, Inhabited

/-- A parameter. With `rest` it gets all arguments that are left, as an array. That one is made before the function is entered. -/
structure Param where
  place : Place
  rest : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What a function is for React. -/
inductive FunctionKind where
  | component | hook | other
deriving DecidableEq, Repr, Inhabited

structure Function (Op Ask : Type) where
  name : Option String := none
  kind : FunctionKind := .other
  /-- What it captures of the functions around it. These come before the parameters when it is called. -/
  context : List Place := []
  params : List Param := []
  /-- A variable that stands for what it returns, for the passes that decide. -/
  returns : Place := { id := 0 }
  entry : Nat
  /-- In the order of the source: a block comes before those that it goes to, except in a loop. -/
  blocks : List (Block Op Ask)
  async : Bool := false
  generator : Bool := false
  directives : List String := []
  loc : Loc := {}
deriving DecidableEq, Repr, Inhabited

end Graph

/-! ## What it means -/

variable {M : Meaning}

/-- What the variables of a function are. One that has nothing yet can be copied, but not used: a run stops there. -/
abbrev Vars (M : Meaning) := Nat → Option M.Value

namespace Vars

def empty : Vars M := fun _ => none

def set (vars : Vars M) (x : Nat) (v : Option M.Value) : Vars M := fun y => if y = x then v else vars y

/-- Several, one after the other. Those for which there is no value have none then. -/
def setAll (vars : Vars M) : List Nat → List M.Value → Vars M
  | [], _ => vars
  | x :: xs, vs => (vars.set x vs.head?).setAll xs vs.tail

/-- With each value changed. -/
def map (k : M.Value → M.Value) (vars : Vars M) : Vars M := fun x => (vars x).map k

/-- The values of some variables, if they all have one. -/
def read (vars : Vars M) : List Nat → Option (List M.Value)
  | [] => some []
  | x :: xs => (vars x).bind fun v => (vars.read xs).map (v :: ·)

/-- The value of an instruction that ended with `v`, and the variables then, if it writes these `targets`. -/
def finish (vars : Vars M) (v : M.Value) : List Nat → M.Value × Vars M
  | [] => (v, vars)
  | x :: xs => ((M.parts v).headD v, vars.setAll (x :: xs) (M.parts v).tail)

/-- What belongs to the first variable whose value is the same as `v`, by the answer to `ask`. -/
def pick {α : Type} (vars : Vars M) (ask : M.Ask) (v : M.Value) (otherwise : α) : List (Nat × α) → Option α
  | [] => some otherwise
  | (x, a) :: arms => (vars x).bind fun w => if M.answer ask [v, w] then some a else pick vars ask v otherwise arms

end Vars

/-- What an instruction comes to. -/
inductive Act (M : Meaning) where
  /-- It has this value, and these are the variables after it. -/
  | gives (v : Option M.Value) (vars : Vars M)
  | runs (op : M.Op) (args : List M.Value)
  | stops

/-- `key` says which number of a place is the variable. -/
def Action.act (key : Place → Nat) (vars : Vars M) : Action M.Op → Act M
  | .load x => .gives (vars (key x)) vars
  | .store _ x y => .gives (vars (key y)) (vars.set (key x) (vars (key y)))
  | .declare _ x => .gives M.undefined (vars.set (key x) M.undefined)
  | .op o args _ _ => match vars.read (args.map key) with
    | some vs => .runs o vs
    | none => .stops

/-- The variables that it reads. -/
def Action.reads {Op : Type} : Action Op → List Place
  | .load y | .store _ _ y => [y]
  | .declare _ _ => []
  | .op _ args _ _ => args

/-- The variables that it writes beside the one for its result. -/
def Action.targets {Op : Type} : Action Op → List Place
  | .load _ => []
  | .store _ x _ | .declare _ x => [x]
  | .op _ _ _ xs => xs

namespace Graph

/-- What a terminal does, without the structure of the source. -/
inductive Exit (Ask : Type) where
  | stops
  | throws (x : Place)
  | returns (x : Place)
  | goes (block : Nat)
  | asks (ask : Ask) (x : Place) (yes no : Nat)
  /-- To the block of the first place whose value is the same as that of `x`. -/
  | picks (ask : Ask) (x : Place) (arms : List (Place × Nat)) (otherwise : Nat)

namespace Terminal
variable {Ask : Type}

def exit : Terminal Ask → Exit Ask
  | .unsupported | .unreachable => .stops
  | .throw x => .throws x
  | .return _ x => .returns x
  | .goto _ b => .goes b
  | .if ask x yes no _ | .branch ask x yes no _ => .asks ask x yes no
  | .switch ask x cases f => .picks ask x (cases.filterMap fun c => c.test.map (·, c.block)) (((cases.find? (·.test.isNone)).map Case.block).getD f)
  | .doWhile loop _ _ => .goes loop
  | .while test _ _ => .goes test
  | .for init _ _ _ _ | .forOf init _ _ _ | .forIn init _ _ => .goes init
  | .logical test _ | .ternary test _ | .optional _ test _ => .goes test
  | .label b _ | .sequence b _ | .maybeThrow b _ | .try b _ _ _ | .scope _ b _ | .prunedScope _ b _ => .goes b

/-- Where a run goes on when an instruction of the block throws. Without one the function ends. -/
def handler : Terminal Ask → Option Handler
  | .maybeThrow _ h => h
  | _ => none

/-- The block after the whole statement or expression. -/
def fallthrough : Terminal Ask → Option Nat
  | .unsupported | .unreachable | .throw _ | .return _ _ | .goto _ _ | .maybeThrow _ _ => none
  | .if _ _ _ _ f | .branch _ _ _ _ f | .switch _ _ _ f | .doWhile _ _ f | .while _ _ f | .for _ _ _ _ f | .forOf _ _ _ f | .forIn _ _ f | .logical _ f | .ternary _ f
  | .optional _ _ f | .label _ f | .sequence _ f | .try _ _ _ f | .scope _ _ f | .prunedScope _ _ f => some f

/-- The blocks that a run can go to from the end of the block. -/
def nexts (t : Terminal Ask) : List Nat := match t with
  | .switch _ _ cases f => cases.map Case.block ++ if cases.any (·.test.isNone) then [] else [f]
  | _ => match t.exit with
    | .stops | .throws _ | .returns _ | .picks .. => []
    | .goes b => [b]
    | .asks _ _ yes no => [yes, no]

/-- The blocks that a run can go to from here, also when something is thrown. -/
def successors (t : Terminal Ask) : List Nat := t.nexts ++ (t.handler.map Handler.block).toList

/-- The variables that it reads. -/
def operands (t : Terminal Ask) : List Place := match t.exit with
  | .stops | .goes _ => []
  | .throws x | .returns x | .asks _ x _ _ => [x]
  | .picks _ x arms _ => x :: arms.map Prod.fst

end Terminal

/-- Where a function is: in a block, with what is left of its instructions, of which the first one is running or comes next; or at its end. -/
inductive At (M : Meaning) where
  | block (id : Nat) (rest : List (Instr M.Op)) (last : Terminal M.Ask) (vars : Vars M)
  | ends (e : End M.Value)
  | stops

/-- The variables when a run comes in from `source`. -/
def Phi.enter (phis : List Phi) (source : Nat) (vars : Vars M) : Vars M := fun x =>
  match phis.find? (·.place.id == x) with
  | some φ => (φ.operands.lookup source).bind fun y => vars y.id
  | none => vars x

namespace Function

def block? {Op Ask : Type} (f : Function Op Ask) (id : Nat) : Option (Block Op Ask) := f.blocks.find? (·.id == id)

variable (f : Function M.Op M.Ask)

/-- From one block to another. -/
def jump (source target : Nat) (vars : Vars M) : At M :=
  match f.block? target with
  | some b => .block b.id b.instrs b.last (Phi.enter b.phis source vars)
  | none => .stops

def enter (args : List M.Value) : At M :=
  f.jump f.entry f.entry (Vars.empty.setAll (f.context.map Place.id ++ f.params.map (·.place.id)) args)

def leave (block : Nat) (vars : Vars M) : Exit M.Ask → Turn M (At M)
  | .stops => .stops
  | .throws x => match vars x.id with
    | some v => .ends (.thrown v)
    | none => .stops
  | .returns x => match vars x.id with
    | some v => .ends (.value v)
    | none => .stops
  | .goes b => .goes (f.jump block b vars)
  | .asks ask x yes no => match vars x.id with
    | some v => .goes (f.jump block (if M.answer ask [v] then yes else no) vars)
    | none => .stops
  | .picks ask x arms otherwise => match (vars x.id).bind fun v => vars.pick ask v otherwise (arms.map fun (y, b) => (y.id, b)) with
    | some b => .goes (f.jump block b vars)
    | none => .stops

def turn : At M → Turn M (At M)
  | .stops => .stops
  | .ends e => .ends e
  | .block b [] last vars => f.leave b vars last.exit
  | .block b (i :: rest) last vars => match i.action.act Place.id vars with
    | .gives v vars => .goes (.block b rest last (vars.set i.lvalue.id v))
    | .runs o vs => .runs o vs
    | .stops => .stops

/-- An instruction that throws writes nothing. -/
def after : At M → End M.Value → At M
  | .block b (i :: rest) last vars, .value v =>
    let (w, vars) := vars.finish v (i.action.targets.map Place.id)
    .block b rest last (vars.set i.lvalue.id w)
  | .block b (_ :: _) last vars, .thrown v => match last.handler with
    | some h => f.jump b h.block (match h.binding with
      | some x => vars.set x.id v
      | none => vars)
    | none => .ends (.thrown v)
  | _, _ => .stops

end Function

def At.map (k : M.Value → M.Value) : At M → At M
  | .block b rest last vars => .block b rest last (vars.map k)
  | .ends e => .ends (e.map k)
  | .stops => .stops

/-- What a function that is written as a graph does. -/
def form (M : Meaning) : Form M where
  Body := Function M.Op M.Ask
  Place := At M
  enter f := f.enter
  turn f := f.turn
  after f := f.after
  map := At.map

end Graph

end ReactCompiler
