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

/-! ## Equality

These types are nested within each other, so it has to be written out. -/

section
variable {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask]

mutual

def Value.same : Value Op Ask → Value Op Ask → Bool
  | .action a, .action a' => a = a'
  | .logical a l r, .logical a' l' r' => a = a' && l.same l' && r.same r'
  | .conditional a t y n, .conditional a' t' y' n' => a = a' && t.same t' && y.same y' && n.same n'
  | .sequence is v, .sequence is' v' => Instr.sameAll is is' && v.same v'
  | .optional o a i r, .optional o' a' i' r' => o = o' && a = a' && i.same i' && r.same r'
  | _, _ => false

def Instr.same : Instr Op Ask → Instr Op Ask → Bool
  | ⟨i, x, v, l⟩, ⟨i', x', v', l'⟩ => i = i' && x = x' && l = l' && v.same v'

def Instr.sameAll : List (Instr Op Ask) → List (Instr Op Ask) → Bool
  | [], [] => true
  | i :: is, i' :: is' => i.same i' && Instr.sameAll is is'
  | _, _ => false

end

mutual

theorem Value.same_iff : ∀ {a b : Value Op Ask}, a.same b = true ↔ a = b
  | .action a, b => by cases b <;> simp [Value.same]
  | .logical a l r, b => by cases b <;> simp [Value.same, l.same_iff, r.same_iff, and_assoc]
  | .conditional a t y n, b => by cases b <;> simp [Value.same, t.same_iff, y.same_iff, n.same_iff, and_assoc]
  | .sequence is v, b => by cases b <;> simp [Value.same, Instr.sameAll_iff (is := is), v.same_iff]
  | .optional o a i r, b => by cases b <;> simp [Value.same, i.same_iff, r.same_iff, and_assoc]

theorem Instr.same_iff : ∀ {a b : Instr Op Ask}, a.same b = true ↔ a = b
  | ⟨i, x, v, l⟩, ⟨i', x', v', l'⟩ => by simp only [Instr.same, Bool.and_eq_true, decide_eq_true_eq, v.same_iff, Instr.mk.injEq]; grind

theorem Instr.sameAll_iff : ∀ {is js : List (Instr Op Ask)}, Instr.sameAll is js = true ↔ is = js
  | [], js => by cases js <;> simp [Instr.sameAll]
  | i :: is, js => by cases js <;> simp [Instr.sameAll, i.same_iff, Instr.sameAll_iff (is := is)]

end

instance : DecidableEq (Value Op Ask) := fun _ _ => decidable_of_iff _ Value.same_iff
instance : DecidableEq (Instr Op Ask) := fun _ _ => decidable_of_iff _ Instr.same_iff

mutual

def Stmt.same : Stmt Op Ask → Stmt Op Ask → Bool
  | .instr i, .instr i' => i = i'
  | .terminal t l i c, .terminal t' l' i' c' => i = i' && l = l' && c = c' && t.same t'
  | .scope s b, .scope s' b' | .prunedScope s b, .prunedScope s' b' => s = s' && Stmt.sameAll b b'
  | _, _ => false

def Stmt.sameAll : List (Stmt Op Ask) → List (Stmt Op Ask) → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => s.same s' && Stmt.sameAll ss ss'
  | _, _ => false

def Terminal.same : Terminal Op Ask → Terminal Op Ask → Bool
  | .break b h, .break b' h' | .continue b h, .continue b' h' => b = b' && h = h'
  | .return x, .return x' | .throw x, .throw x' => x = x'
  | .switch a x cs, .switch a' x' cs' => a = a' && x = x' && Case.sameAll cs cs'
  | .doWhile b a t, .doWhile b' a' t' => a = a' && t = t' && Stmt.sameAll b b'
  | .while a t b, .while a' t' b' => a = a' && t = t' && Stmt.sameAll b b'
  | .for i a t u b, .for i' a' t' u' b' => i = i' && a = a' && t = t' && u = u' && Stmt.sameAll b b'
  | .forOf i a t b, .forOf i' a' t' b' => i = i' && a = a' && t = t' && Stmt.sameAll b b'
  | .forIn a i b, .forIn a' i' b' => a = a' && i = i' && Stmt.sameAll b b'
  | .if a x y n, .if a' x' y' n' => a = a' && x = x' && Stmt.sameAll y y' && Stmt.sameSome n n'
  | .label b, .label b' => Stmt.sameAll b b'
  | .try b x h, .try b' x' h' => x = x' && Stmt.sameAll b b' && Stmt.sameAll h h'
  | _, _ => false

def Stmt.sameSome : Option (List (Stmt Op Ask)) → Option (List (Stmt Op Ask)) → Bool
  | none, none => true
  | some b, some b' => Stmt.sameAll b b'
  | _, _ => false

def Case.same : Case Op Ask → Case Op Ask → Bool
  | ⟨x, b⟩, ⟨x', b'⟩ => x = x' && Stmt.sameAll b b'

def Case.sameAll : List (Case Op Ask) → List (Case Op Ask) → Bool
  | [], [] => true
  | c :: cs, c' :: cs' => c.same c' && Case.sameAll cs cs'
  | _, _ => false

end

mutual

theorem Stmt.same_iff : ∀ {a b : Stmt Op Ask}, a.same b = true ↔ a = b
  | .instr i, b => by cases b <;> simp [Stmt.same]
  | .terminal t l i c, b => by cases b <;> simp only [Stmt.same, Bool.and_eq_true, decide_eq_true_eq, t.same_iff, Stmt.terminal.injEq, reduceCtorEq, Bool.false_eq_true]; grind
  | .scope s b, c => by cases c <;> simp [Stmt.same, Stmt.sameAll_iff (ss := b)]
  | .prunedScope s b, c => by cases c <;> simp [Stmt.same, Stmt.sameAll_iff (ss := b)]

theorem Stmt.sameAll_iff : ∀ {ss ts : List (Stmt Op Ask)}, Stmt.sameAll ss ts = true ↔ ss = ts
  | [], ts => by cases ts <;> simp [Stmt.sameAll]
  | s :: ss, ts => by cases ts <;> simp [Stmt.sameAll, s.same_iff, Stmt.sameAll_iff (ss := ss)]

theorem Terminal.same_iff : ∀ {a b : Terminal Op Ask}, a.same b = true ↔ a = b
  | .break l h, b => by cases b <;> simp [Terminal.same]
  | .continue l h, b => by cases b <;> simp [Terminal.same]
  | .return x, b => by cases b <;> simp [Terminal.same]
  | .throw x, b => by cases b <;> simp [Terminal.same]
  | .switch a x cs, b => by cases b <;> simp [Terminal.same, Case.sameAll_iff (cs := cs), and_assoc]
  | .doWhile b a t, c => by cases c <;> simp only [Terminal.same, Bool.and_eq_true, decide_eq_true_eq, Stmt.sameAll_iff (ss := b), Terminal.doWhile.injEq, reduceCtorEq, Bool.false_eq_true]; grind
  | .while a t b, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := b), and_assoc]
  | .for i a t u b, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := b), and_assoc]
  | .forOf i a t b, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := b), and_assoc]
  | .forIn a i b, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := b), and_assoc]
  | .if a x y n, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := y), Stmt.sameSome_iff (b := n), and_assoc]
  | .label b, c => by cases c <;> simp [Terminal.same, Stmt.sameAll_iff (ss := b)]
  | .try b x h, c => by cases c <;> simp only [Terminal.same, Bool.and_eq_true, decide_eq_true_eq, Stmt.sameAll_iff (ss := b), Stmt.sameAll_iff (ss := h), Terminal.try.injEq, reduceCtorEq, Bool.false_eq_true]; grind

theorem Stmt.sameSome_iff : ∀ {b c : Option (List (Stmt Op Ask))}, Stmt.sameSome b c = true ↔ b = c
  | none, c => by cases c <;> simp [Stmt.sameSome]
  | some b, c => by cases c <;> simp [Stmt.sameSome, Stmt.sameAll_iff (ss := b)]

theorem Case.same_iff : ∀ {a b : Case Op Ask}, a.same b = true ↔ a = b
  | ⟨x, b⟩, ⟨x', b'⟩ => by simp [Case.same, Stmt.sameAll_iff (ss := b)]

theorem Case.sameAll_iff : ∀ {cs ds : List (Case Op Ask)}, Case.sameAll cs ds = true ↔ cs = ds
  | [], ds => by cases ds <;> simp [Case.sameAll]
  | c :: cs, ds => by cases ds <;> simp [Case.sameAll, c.same_iff, Case.sameAll_iff (cs := cs)]

end

instance : DecidableEq (Stmt Op Ask) := fun _ _ => decidable_of_iff _ Stmt.same_iff
instance : DecidableEq (Terminal Op Ask) := fun _ _ => decidable_of_iff _ Terminal.same_iff
instance : DecidableEq (Case Op Ask) := fun _ _ => decidable_of_iff _ Case.same_iff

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
deriving DecidableEq, Repr

/-! ## What it means -/

/-- All loops are this one, and begin at different parts of it: the test, and if the answer is yes the body, and then the update if there is one, and the test again. -/
structure Loop (Op Ask : Type) where
  label : Option Nat
  ask : Ask
  test : Value Op Ask
  update : Option (Value Op Ask) := none
  body : List (Stmt Op Ask)
deriving DecidableEq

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
  /-- The parts of a loop: what comes before it, -/
  | init (loop : Loop Op Ask)
  | test (loop : Loop Op Ask)
  | body (loop : Loop Op Ask)
  | update (loop : Loop Op Ask)
  /-- A statement with a label. -/
  | label (id : Nat)
  | switch
  | try (binding : Option Place) (handler : List (Stmt Op Ask))
  | scope (scope : Scope Ask)
deriving DecidableEq

section
variable {Op Ask : Type}

/-- The label that a `break` can use. -/
def Label.written : Option Label → Option Nat
  | some ⟨l, false⟩ => some l
  | _ => none

/-- A statement other than a loop, with its label. -/
def labeled (label : Option Label) (around : List (Frame Op Ask)) : List (Frame Op Ask) := match Label.written label with
  | some l => .label l :: around
  | none => around

/-- What is left after a `break`, with a label or without. -/
def breaks (label : Option Nat) : List (Frame Op Ask) → Option (List (Frame Op Ask))
  | [] => none
  | .label l :: around => if label = some l then some around else breaks label around
  | .switch :: around => if label = none then some around else breaks label around
  | .body loop :: around => if label = none ∨ label = loop.label then some around else breaks label around
  | _ :: around => breaks label around

/-- The loop that a `continue` goes on with, with a label or without, and what is around that. -/
def continues (label : Option Nat) : List (Frame Op Ask) → Option (Loop Op Ask × List (Frame Op Ask))
  | [] => none
  | .body loop :: around => if label = none ∨ label = loop.label then some (loop, around) else continues label around
  | _ :: around => continues label around

/-- What runs when something is thrown, with the variable for it, and what is around that. -/
def catches : List (Frame Op Ask) → Option (Option Place × List (Stmt Op Ask) × List (Frame Op Ask))
  | [] => none
  | .try x handler :: around => some (x, handler, around)
  | _ :: around => catches around

/-- The cases that have a test, each with what runs from there on. -/
def Case.arms : List (Case Op Ask) → List (Place × List (Stmt Op Ask))
  | [] => []
  | ⟨none, _⟩ :: cases => arms cases
  | ⟨some x, body⟩ :: cases => (x, body ++ cases.flatMap Case.body) :: arms cases

/-- What runs when it's none of them: all from the default on, or nothing. -/
def Case.default : List (Case Op Ask) → List (Stmt Op Ask)
  | [] => []
  | ⟨none, body⟩ :: cases => body ++ cases.flatMap Case.body
  | ⟨some _, _⟩ :: cases => default cases

end

/-- What runs now. -/
inductive Now (M : Meaning) where
  /-- Some statements. When none is left, it goes on with what is around them. -/
  | stmts (rest : List (Stmt M.Op M.Ask))
  | value (value : Value M.Op M.Ask)
  /-- There is a value, for what is around it. `short` says that it is that of an `a?.b` without an `a`: then nothing is done with it in the same chain. -/
  | given (short : Bool) (v : Option M.Value)

/-- Where a function is. -/
inductive At (M : Meaning) where
  | inside (now : Now M) (around : List (Frame M.Op M.Ask)) (vars : Vars M)
  | ends (e : End M.Value)
  | stops

variable {M : Meaning}

/-- Writes a variable, if there is one. -/
def write (vars : Vars M) (x : Option Place) (v : Option M.Value) : Vars M := match x with
  | some x => vars.set x.decl v
  | none => vars

/-- One of two ways, by the answer for a value. Without a value there is none. -/
def choose (ask : M.Ask) (v : Option M.Value) (yes no : At M) : Turn M (At M) := match v with
  | some v => .goes (if M.answer ask [v] then yes else no)
  | none => .stops

/-- The next turn of a loop begins. -/
def Loop.again (loop : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (vars : Vars M) : At M := match loop.update with
  | some u => .inside (.value u) (.update loop :: around) vars
  | none => .inside (.value loop.test) (.test loop :: around) vars

/-- Some statements are done. A function that comes to its end returns *undefined*. -/
def done (vars : Vars M) : List (Frame M.Op M.Ask) → Turn M (At M)
  | [] => .ends (.value M.undefined)
  | .stmts rest :: around => .goes (.inside (.stmts rest) around vars)
  | .body loop :: around => .goes (loop.again around vars)
  | .label _ :: around | .switch :: around | .try _ _ :: around => .goes (.inside (.stmts []) around vars)
  | .scope s :: around => match s.earlyReturn with
    | none => .goes (.inside (.stmts []) around vars)
    | some r => choose r.ask (vars r.test.decl) (.inside (.stmts [.terminal (.return r.value)]) [] vars) (.inside (.stmts []) around vars)
  | _ => .stops

/-- There is a value. -/
def give (short : Bool) (v : Option M.Value) (vars : Vars M) : List (Frame M.Op M.Ask) → Turn M (At M)
  | .assign x rest :: around => .goes (.inside (.stmts rest) around (write vars x v))
  | .before x rest w :: around => .goes (.inside (.value (.sequence rest w)) around (write vars x v))
  | .logical ask right :: around => choose ask v (.inside (.given false v) around vars) (.inside (.value right) around vars)
  | .conditional ask yes no :: around => choose ask v (.inside (.value yes) around vars) (.inside (.value no) around vars)
  | .optional ask x rest :: around =>
    if short then .goes (.inside (.given true v) around vars)
    else choose ask v (.inside (.value rest) around (write vars x v)) (.inside (.given true M.undefined) around (write vars x v))
  | .init loop :: around | .update loop :: around => .goes (.inside (.value loop.test) (.test loop :: around) vars)
  | .test loop :: around => choose loop.ask v (.inside (.stmts loop.body) (.body loop :: around) vars) (.inside (.stmts []) around vars)
  | _ => .stops

/-- `around` begins with the statements that come after it. -/
def Terminal.turn (label : Option Label) (around : List (Frame M.Op M.Ask)) (vars : Vars M) : Terminal M.Op M.Ask → Turn M (At M)
  | .break l how => match how with
    | .implicit => .goes (.inside (.stmts []) around vars)
    | _ => match breaks (if how = .labeled then some l else none) around with
      | some around => .goes (.inside (.stmts []) around vars)
      | none => .stops
  | .continue l how => match how with
    | .implicit => .goes (.inside (.stmts []) around vars)
    | _ => match continues (if how = .labeled then some l else none) around with
      | some (loop, around) => .goes (loop.again around vars)
      | none => .stops
  | .return x => match vars x.decl with
    | some v => .ends (.value v)
    | none => .stops
  | .throw x => match catches around with
    | some (y, handler, around) => .goes (.inside (.stmts handler) around (write vars y (vars x.decl)))
    | none => match vars x.decl with
      | some v => .ends (.thrown v)
      | none => .stops
  | .switch ask x cases => match (vars x.decl).bind fun v => vars.pick ask v (Case.default cases) ((Case.arms cases).map fun (y, body) => (y.decl, body)) with
    | some body => .goes (.inside (.stmts body) (.switch :: labeled label around) vars)
    | none => .stops
  | .doWhile body ask test => .goes (.inside (.stmts body) (.body { label := Label.written label, ask, test, body } :: around) vars)
  | .while ask test body => .goes (.inside (.value test) (.test { label := Label.written label, ask, test, body } :: around) vars)
  | .for init ask test update body => .goes (.inside (.value init) (.init { label := Label.written label, ask, test, update, body } :: around) vars)
  | .forOf init ask test body => .goes (.inside (.value init) (.init { label := Label.written label, ask, test, body } :: around) vars)
  | .forIn ask init body => .goes (.inside (.value init) (.test { label := Label.written label, ask, test := init, body } :: around) vars)
  | .if ask x yes no => choose ask (vars x.decl) (.inside (.stmts yes) (labeled label around) vars) (.inside (.stmts (no.getD [])) (labeled label around) vars)
  | .label body => .goes (.inside (.stmts body) (labeled label around) vars)
  | .try body x handler => .goes (.inside (.stmts body) (.try x handler :: labeled label around) vars)

def turn : At M → Turn M (At M)
  | .stops => .stops
  | .ends e => .ends e
  | .inside (.stmts []) around vars => done vars around
  | .inside (.stmts (s :: rest)) around vars => match s with
    | .instr i => .goes (.inside (.value i.value) (.assign i.lvalue rest :: around) vars)
    | .scope s body => .goes (.inside (.stmts body) (.scope s :: .stmts rest :: around) vars)
    | .prunedScope _ body => .goes (.inside (.stmts body) (.stmts rest :: around) vars)
    | .terminal t label _ _ => t.turn label (.stmts rest :: around) vars
  | .inside (.given short v) around vars => give short v vars around
  | .inside (.value v) around vars => match v with
    | .action a => match a.act Place.decl vars with
      | .gives v vars => .goes (.inside (.given false v) around vars)
      | .runs o vs => .runs o vs
      | .stops => .stops
    | .logical ask left right => .goes (.inside (.value left) (.logical ask right :: around) vars)
    | .conditional ask test yes no => .goes (.inside (.value test) (.conditional ask yes no :: around) vars)
    | .sequence [] v => .goes (.inside (.value v) around vars)
    | .sequence (i :: rest) v => .goes (.inside (.value i.value) (.before i.lvalue rest v :: around) vars)
    | .optional _ ask object rest => .goes (.inside (.value object.value) (.optional ask object.lvalue rest :: around) vars)

/-- An instruction that throws writes nothing. -/
def after : At M → End M.Value → At M
  | .inside (.value (.action a)) around vars, .value v =>
    let (w, vars) := vars.finish v (a.targets.map Place.decl)
    .inside (.given false w) around vars
  | .inside (.value (.action _)) around vars, .thrown v => match catches around with
    | some (x, handler, around) => .inside (.stmts handler) around (write vars x v)
    | none => .ends (.thrown v)
  | _, _ => .stops

def Function.enter (f : Function M.Op M.Ask) (args : List M.Value) : At M :=
  .inside (.stmts f.body) [] (Vars.empty.setAll (f.context.map Place.decl ++ f.params.map (·.place.decl)) args)

def Now.map (k : M.Value → M.Value) : Now M → Now M
  | .given short v => .given short (v.map k)
  | now => now

def At.map (k : M.Value → M.Value) : At M → At M
  | .inside now around vars => .inside (now.map k) around (vars.map k)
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
