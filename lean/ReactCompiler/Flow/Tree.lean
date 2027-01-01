import ReactCompiler.Flow.Graph

/-!
# The tree: a function as nested statements

This is React Compiler's ReactiveFunction. It has the statements of JavaScript again, and expressions within expressions where the order needs it: `a && b`, `a ? b : c`, `a, b` and `a?.b`.
The blocks that are to be remembered are statements, too.

All versions of a variable of the source are one variable here (`Place.decl`), as they are when it's printed.

A block that is remembered runs every time here. What it does when it can be skipped is in `ReactCompiler.Blocks`.
-/

namespace ReactCompiler.Tree

mutual

/-- What gives a value. -/
inductive Value (Op Ask : Type) where
  | action (action : Action Op)
  /-- `a && b`, `a || b`, `a ?? b`: the value of `left` when the answer for it is yes, and otherwise that of `right`. -/
  | logical (ask : Ask) (left right : Value Op Ask)
  /-- `a ? b : c` -/
  | conditional (ask : Ask) (test yes no : Value Op Ask)
  /-- `a, b`: some instructions, and then the value. -/
  | sequence (before : List (Instr Op Ask)) (value : Value Op Ask)
  /-- A part of `a?.b.c`. `object` is what comes before it, and `rest` what is done with that. When the answer for the object is no, the whole is *undefined*, with all that comes after this
  part (`.c` for `a?.b`). `optional` says whether this part has the question mark; without one the answer is yes. -/
  | optional (optional : Bool) (ask : Ask) (object : Instr Op Ask) (rest : Value Op Ask)
deriving Repr

structure Instr (Op Ask : Type) where
  id : Nat := 0
  /-- Without one the value isn't used. -/
  lvalue : Option Place
  value : Value Op Ask
  loc : Loc := {}
deriving Repr

end

/-- How a `break` or a `continue` is written. -/
inductive Target where
  /-- Not at all: the run goes there anyway. -/
  | implicit
  /-- With the label. -/
  | labeled
  /-- Without one: to the innermost loop, or also the innermost `switch` for a `break`. -/
  | unlabeled
deriving DecidableEq, Repr, Inhabited

/-- The label of a statement. One that is `implicit` isn't written, and nothing can go to it. -/
structure Label where
  id : Nat
  implicit : Bool := false
deriving DecidableEq, Repr, Inhabited

mutual

inductive Stmt (Op Ask : Type) where
  | instr (instr : Instr Op Ask)
  | terminal (terminal : Terminal Op Ask) (label : Option Label := none) (id : Nat := 0) (loc : Loc := {})
  /-- A block that is remembered. -/
  | scope (scope : Scope Ask) (body : List (Stmt Op Ask))
  /-- One that was given up. -/
  | prunedScope (scope : Scope Ask) (body : List (Stmt Op Ask))
deriving Repr

inductive Terminal (Op Ask : Type) where
  | break (target : Nat) (how : Target)
  | continue (target : Nat) (how : Target)
  | return (value : Place)
  | throw (value : Place)
  /-- `ask` is about two values, that of `test` and that of the case. A case runs on into the next one. -/
  | switch (ask : Ask) (test : Place) (cases : List (Case Op Ask))
  | doWhile (loop : List (Stmt Op Ask)) (ask : Ask) (test : Value Op Ask)
  | while (ask : Ask) (test : Value Op Ask) (loop : List (Stmt Op Ask))
  | for (init : Value Op Ask) (ask : Ask) (test : Value Op Ask) (update : Option (Value Op Ask)) (loop : List (Stmt Op Ask))
  /-- `init` gets the iterator, and `test` the next value. -/
  | forOf (init : Value Op Ask) (ask : Ask) (test : Value Op Ask) (loop : List (Stmt Op Ask))
  /-- `init` gets the next name. -/
  | forIn (ask : Ask) (init : Value Op Ask) (loop : List (Stmt Op Ask))
  | if (ask : Ask) (test : Place) (yes : List (Stmt Op Ask)) (no : Option (List (Stmt Op Ask)))
  | label (block : List (Stmt Op Ask))
  | try (block : List (Stmt Op Ask)) (binding : Option Place) (handler : List (Stmt Op Ask))
deriving Repr

/-- Without a `test` it's the default. -/
structure Case (Op Ask : Type) where
  test : Option Place
  body : List (Stmt Op Ask)
deriving Repr

end

structure Function (Op Ask : Type) where
  name : Option String := none
  kind : Graph.FunctionKind := .other
  /-- What it captures of the functions around it. These come before the parameters when it is called. -/
  context : List Place := []
  params : List Graph.Param := []
  body : List (Stmt Op Ask)
  async : Bool := false
  generator : Bool := false
  directives : List String := []
  loc : Loc := {}
deriving Repr

/-! ## What it means -/

/-- All loops are this one, and begin at different parts of it: the test, and if the answer is yes the body, and then the update if there is one, and the test again. -/
structure Loop (Op Ask : Type) where
  label : Option Nat
  ask : Ask
  test : Value Op Ask
  update : Option (Value Op Ask) := none
  body : List (Stmt Op Ask)

/-- What is left to do around what runs now, from the inside to the outside. -/
inductive Frame (Op Ask : Type) where
  /-- The statements that come next. -/
  | stmts (rest : List (Stmt Op Ask))
  /-- An instruction waits for its value. Then the other statements run, -/
  | assign (lvalue : Option Place) (rest : List (Stmt Op Ask))
  /-- or what is left of a sequence. -/
  | before (lvalue : Option Place) (rest : List (Instr Op Ask)) (value : Value Op Ask)
  | logical (ask : Ask) (right : Value Op Ask)
  | conditional (ask : Ask) (yes no : Value Op Ask)
  | optional (ask : Ask) (lvalue : Option Place) (rest : Value Op Ask)
  /-- The parts of a loop. What came before the loop, -/
  | init (loop : Loop Op Ask)
  | test (loop : Loop Op Ask)
  | body (loop : Loop Op Ask)
  | update (loop : Loop Op Ask)
  /-- A statement with a label. -/
  | label (id : Nat)
  | switch
  | try (binding : Option Place) (handler : List (Stmt Op Ask))
  | scope (scope : Scope Ask)

/-- What runs now. -/
inductive Now (Op Ask : Type) where
  | stmts (rest : List (Stmt Op Ask))
  | value (value : Value Op Ask)

/-- Where a function is. -/
inductive At (M : Meaning) where
  | inside (now : Now M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (vars : Vars M)
  | ends (e : End M.Value)
  | stops

variable {M : Meaning}

/-- Writes a variable, if there is one. -/
def write (vars : Vars M) (x : Option Place) (v : M.Value) : Vars M := match x with
  | some x => vars.set x.decl v
  | none => vars

/-- The body of a loop is done. -/
def Loop.again (loop : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (vars : Vars M) : At M := match loop.update with
  | some u => .inside (.value u) (.update loop :: around) vars
  | none => .inside (.value loop.test) (.test loop :: around) vars

/-- Some statements are done. A function that comes to its end returns *undefined*. -/
def done (vars : Vars M) : List (Frame M.Op M.Ask) → At M
  | [] => .ends (.value M.undefined)
  | .stmts rest :: around => .inside (.stmts rest) around vars
  | .body loop :: around => loop.again around vars
  | .label _ :: around | .switch :: around | .try _ _ :: around => done vars around
  | .scope s :: around => match s.earlyReturn with
    | none => done vars around
    | some r => match vars r.test.decl with
      | none => .stops
      | some v => if M.answer r.ask [v] then match vars r.value.decl with
          | some w => .ends (.value w)
          | none => .stops
        else done vars around
  | _ => .stops

/-- There is a value. `short` says that it is that of an `a?.b` without an `a`: then nothing is done with it in the same chain. -/
def give (short : Bool) (v : M.Value) (vars : Vars M) : List (Frame M.Op M.Ask) → At M
  | .assign x rest :: around => .inside (.stmts rest) around (write vars x v)
  | .before x rest w :: around => .inside (.value (.sequence rest w)) around (write vars x v)
  | .logical ask right :: around => if M.answer ask [v] then give false v vars around else .inside (.value right) around vars
  | .conditional ask yes no :: around => .inside (.value (if M.answer ask [v] then yes else no)) around vars
  | .optional ask x rest :: around =>
    if short then give true v vars around
    else if M.answer ask [v] then .inside (.value rest) around (write vars x v)
    else give true M.undefined (write vars x v) around
  | .init loop :: around | .update loop :: around => .inside (.value loop.test) (.test loop :: around) vars
  | .test loop :: around => if M.answer loop.ask [v] then .inside (.stmts loop.body) (.body loop :: around) vars else done vars around
  | _ => .stops

/-- Something is thrown. -/
def throws (v : M.Value) (vars : Vars M) : List (Frame M.Op M.Ask) → At M
  | [] => .ends (.thrown v)
  | .try x handler :: around => .inside (.stmts handler) around (write vars x v)
  | _ :: around => throws v vars around

/-- A `break`, with a label or without. -/
def breaks (label : Option Nat) (vars : Vars M) : List (Frame M.Op M.Ask) → At M
  | [] => .stops
  | .label l :: around => if label = some l then done vars around else breaks label vars around
  | .switch :: around => if label = none then done vars around else breaks label vars around
  | .body loop :: around => if label = none ∨ label = loop.label then done vars around else breaks label vars around
  | _ :: around => breaks label vars around

/-- A `continue`, with a label or without. -/
def continues (label : Option Nat) (vars : Vars M) : List (Frame M.Op M.Ask) → At M
  | [] => .stops
  | .body loop :: around => if label = none ∨ label = loop.label then loop.again around vars else continues label vars around
  | _ :: around => continues label vars around

/-- The statements of the first case whose value is the same as `v` and of all after it, or else those from the default on, or else none. -/
def pick (vars : Vars M) (ask : M.Ask) (v : M.Value) (otherwise : List (Stmt M.Op M.Ask)) : List (Case M.Op M.Ask) → Option (List (Stmt M.Op M.Ask))
  | [] => some otherwise
  | ⟨none, b⟩ :: cases => pick vars ask v (b ++ cases.flatMap Case.body) cases
  | ⟨some x, b⟩ :: cases => (vars x.decl).bind fun w => if M.answer ask [v, w] then some (b ++ cases.flatMap Case.body) else pick vars ask v otherwise cases

/-- The label that a `break` can use. -/
def Label.written : Option Label → Option Nat
  | some ⟨l, false⟩ => some l
  | _ => none

/-- A statement other than a loop, with its label. -/
def labeled (label : Option Label) (around : List (Frame M.Op M.Ask)) : List (Frame M.Op M.Ask) := match Label.written label with
  | some l => .label l :: around
  | none => around

/-- `around` begins with the statements that come after it. -/
def Terminal.turn (label : Option Label) (around : List (Frame M.Op M.Ask)) (vars : Vars M) : Terminal M.Op M.Ask → Turn M (At M)
  | .break _ .implicit | .continue _ .implicit => .goes (done vars around)
  | .break l .labeled => .goes (breaks (some l) vars around)
  | .break _ .unlabeled => .goes (breaks none vars around)
  | .continue l .labeled => .goes (continues (some l) vars around)
  | .continue _ .unlabeled => .goes (continues none vars around)
  | .return x => match vars x.decl with
    | some v => .ends (.value v)
    | none => .stops
  | .throw x => match vars x.decl with
    | some v => .goes (throws v vars around)
    | none => .stops
  | .switch ask x cases => match (vars x.decl).bind fun v => pick vars ask v [] cases with
    | some body => .goes (.inside (.stmts body) (.switch :: labeled label around) vars)
    | none => .stops
  | .doWhile body ask test =>
    let loop := { label := Label.written label, ask, test, body }
    .goes (.inside (.stmts body) (.body loop :: around) vars)
  | .while ask test body => .goes (.inside (.value test) (.test { label := Label.written label, ask, test, body } :: around) vars)
  | .for init ask test update body => .goes (.inside (.value init) (.init { label := Label.written label, ask, test, update, body } :: around) vars)
  | .forOf init ask test body => .goes (.inside (.value init) (.init { label := Label.written label, ask, test, body } :: around) vars)
  | .forIn ask init body => .goes (.inside (.value init) (.test { label := Label.written label, ask, test := init, body } :: around) vars)
  | .if ask x yes no => match vars x.decl with
    | some v => .goes (.inside (.stmts (if M.answer ask [v] then yes else no.getD [])) (labeled label around) vars)
    | none => .stops
  | .label body => .goes (.inside (.stmts body) (labeled label around) vars)
  | .try body x handler => .goes (.inside (.stmts body) (.try x handler :: labeled label around) vars)

def turn : At M → Turn M (At M)
  | .stops => .stops
  | .ends e => .ends e
  | .inside (.stmts []) around vars => .goes (done vars around)
  | .inside (.stmts (s :: rest)) around vars => match s with
    | .instr i => .goes (.inside (.value i.value) (.assign i.lvalue rest :: around) vars)
    | .scope s body => .goes (.inside (.stmts body) (.scope s :: .stmts rest :: around) vars)
    | .prunedScope _ body => .goes (.inside (.stmts body) (.stmts rest :: around) vars)
    | .terminal t label _ _ => t.turn label (.stmts rest :: around) vars
  | .inside (.value v) around vars => match v with
    | .action a => match a.act Place.decl vars with
      | .gives v vars => .goes (give false v vars around)
      | .runs o vs => .runs o vs
      | .stops => .stops
    | .logical ask left right => .goes (.inside (.value left) (.logical ask right :: around) vars)
    | .conditional ask test yes no => .goes (.inside (.value test) (.conditional ask yes no :: around) vars)
    | .sequence [] v => .goes (.inside (.value v) around vars)
    | .sequence (i :: rest) v => .goes (.inside (.value i.value) (.before i.lvalue rest v :: around) vars)
    | .optional _ ask object rest => .goes (.inside (.value object.value) (.optional ask object.lvalue rest :: around) vars)

def after : At M → End M.Value → At M
  | .inside (.value (.action a)) around vars, .value v =>
    let (w, vars) := a.finish Place.decl vars v
    give false w vars around
  | .inside (.value (.action _)) around vars, .thrown v => throws v vars around
  | _, _ => .stops

def Function.enter (f : Function M.Op M.Ask) (args : List M.Value) : At M :=
  .inside (.stmts f.body) [] (Vars.empty.setAll (f.context.map Place.decl ++ f.params.map (·.place.decl)) args)

def At.map (k : M.Value → M.Value) : At M → At M
  | .inside now around vars => .inside now around (vars.map k)
  | .ends e => .ends (e.map k)
  | .stops => .stops

/-- What a function that is written as a tree does. -/
def form (M : Meaning) : Form M where
  Body := Function M.Op M.Ask
  Place := At M
  enter := Function.enter
  turn _ := turn
  after _ := after
  map := At.map

end ReactCompiler.Tree
