import Facts.Syntax.Tree
import ReactCompiler.Code.Lower
import ReactCompiler.Code.Memo
import ReactCompiler.Code.Tidy
import ReactCompiler.Flow.Tree

/-!
# From the tree to the source

`codegen` is React Compiler's `CodegenReactiveFunction.ts`: it makes the syntax tree of a function from the compiler's tree.

An instruction whose value is used once becomes a part of the expression that uses it, as long as everything is still evaluated in the same order. So the values that are not yet written down
wait in a list, in their order, and an instruction can take the last ones. Whatever can't be taken in this way gets a variable.

Nothing here has to be trusted: what comes out is checked against the tree (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Facts (Source)
open Facts.Syntax
open Ecma.Notation (NumberLit)
open Std (HashMap HashSet)

namespace Codegen

/-- The functions of a program as trees. -/
abbrev Trees := HashMap Fn (Tree.Function Op Ask)

/-! ## What the instructions do with the variables -/

def argsOf : Action Op → List Place
  | .load x | .store _ _ x => [x]
  | .declare .. => []
  | .op _ args _ _ => args

def targetsOf : Action Op → List Place
  | .load _ => []
  | .store _ x _ | .declare _ x => [x]
  | .op _ _ _ ts => ts

/-- The instructions of one that gives a variable what they have given it already. -/
def ownParts (i : Tree.Instr Op Ask) : Option (List (Tree.Instr Op Ask)) := i.lvalue.bind fun x => go x.decl i.value
where
  go (x : Nat) : Tree.Value Op Ask → Option (List (Tree.Instr Op Ask))
    | .sequence is v => (go x v).map (is ++ ·)
    | .action (.load y) => if x == y.decl then some [] else none
    | _ => none

mutual
/-- Each value in a value, with the variable that gets it. The last part of one has the variable of the whole. -/
partial def eachValue {α : Type} (f : α → Option Place → Tree.Value Op Ask → α) (x : Option Place) (a : α) (v : Tree.Value Op Ask) : α :=
  let a := f a x v
  match v with
  | .action _ => a
  | .logical _ l r => eachValue f none (eachValue f none a l) r
  | .conditional _ c y n => eachValue f none (eachValue f none (eachValue f none a c) y) n
  | .sequence is v => eachValue f none (is.foldl (eachInstr f) a) v
  | .optional _ _ o v => eachValue f none (eachInstr f a o) v
partial def eachInstr {α : Type} (f : α → Option Place → Tree.Value Op Ask → α) (a : α) (i : Tree.Instr Op Ask) : α := match ownParts i with
  | some is => is.foldl (eachInstr f) a
  | none => eachValue f i.lvalue a i.value
end

/-- The same for statements. `g` gets the variables that the statements themselves read. -/
partial def eachStmt {α : Type} (f : α → Option Place → Tree.Value Op Ask → α) (g : α → List Place → α) (a : α) : Tree.Stmt Op Ask → α
  | .instr i => eachInstr f a i
  | .scope s body => body.foldl (eachStmt f g) (g a (s.dependencies.map (·.place) ++ s.declarations.map (·.1) ++ s.reassignments))
  | .prunedScope _ body => body.foldl (eachStmt f g) a
  | .terminal t _ _ _ =>
    let value := eachValue f none
    match t with
    | .break .. | .continue .. => a
    | .return x | .throw x => g a [x]
    | .switch _ x cases => cases.foldl (fun a c => c.body.foldl (eachStmt f g) (g a c.test.toList)) (g a [x])
    | .doWhile body _ c | .while _ c body => body.foldl (eachStmt f g) (value a c)
    | .for i _ c u body => body.foldl (eachStmt f g) (u.toList.foldl value (value (value a i) c))
    | .forOf i _ c body => body.foldl (eachStmt f g) (value (value a i) c)
    | .forIn _ i body => body.foldl (eachStmt f g) (value a i)
    | .if _ x yes no => (no.getD []).foldl (eachStmt f g) (yes.foldl (eachStmt f g) (g a [x]))
    | .label body => body.foldl (eachStmt f g) a
    | .try body _ handler => handler.foldl (eachStmt f g) (body.foldl (eachStmt f g) a)

/-- The instruction that gives a value its last part. -/
partial def lastOf : Tree.Value Op Ask → Option (Action Op)
  | .action a => some a
  | .sequence _ v | .optional _ _ _ v => lastOf v
  | .logical .. | .conditional .. => none

/-- The object of a property, and its key if that is a variable. -/
abbrev At := Nat × Option Nat

def readsAt : Action Op → Option At
  | .op (.propertyLoad _) [o] _ _ => some (o.decl, none)
  | .op .computedLoad [o, k] _ _ => some (o.decl, some k.decl)
  | .op .loadForUpdate [o, _] _ [k] => some (o.decl, some k.decl)
  | _ => none

def writesAt : Action Op → Option (At × Nat)
  | .op (.propertyStore _) [o, v] _ _ => some ((o.decl, none), v.decl)
  | .op .computedStore [o, k, v] _ _ => some ((o.decl, some k.decl), v.decl)
  | _ => none

/-- What is known of a function before it's written down. -/
structure Counts where
  /-- The instruction that gives a variable its value. -/
  defs : HashMap Nat (Action Op) := {}
  uses : HashMap Nat Nat := {}
  writes : HashMap Nat Nat := {}
  /-- The variables of those that write `o.k` in `o.k ??= v`. -/
  logical : HashSet Nat := {}

def count (m : HashMap Nat Nat) (xs : List Place) : HashMap Nat Nat := xs.foldl (fun m x => m.insert x.decl (m.getD x.decl 0 + 1)) m

/-- The instruction that a value comes from, through copies. -/
partial def Counts.source (c : Counts) (a : Action Op) : Action Op := match a with
  | .load x => match c.defs[x.decl]? with | some b => c.source b | none => a
  | a => a

/-- The property that the value of a variable comes from: for `o.k` itself, for `o.k + e`, and for what `o.k++` writes. -/
def Counts.origin (c : Counts) (x : Nat) : Option At := (c.defs[x]?).bind fun a =>
  let first (v : Place) := (c.defs[v.decl]?).bind fun a => readsAt (c.source a)
  match a with
  | .op (.binary _) [v, _] _ _ | .op (.update _ _) [v] _ _ => first v
  | a => readsAt (c.source a)

def Counts.isChange (c : Counts) (x : Nat) : Bool := (c.defs[x]?).any fun | .op (.binary _) .. | .op (.update _ _) .. => true | _ => false

/-- `o.m(a)` uses `o` twice, and so does `o.k += a`, but it's written down once. These are the operands that another instruction has written down. -/
def Counts.joined (c : Counts) (lvalue : Option Place) (a : Action Op) : List Nat := match a with
  | .op (.methodCall _) (o :: f :: _) _ _ => if (c.origin f.decl).any fun p => p.1 == o.decl then [o.decl] else []
  | a => match writesAt a with
    | some (at_, v) => if c.isChange v && c.origin v == some at_ || lvalue.any (c.logical.contains ·.decl) then at_.1 :: at_.2.toList else []
    | none => []

def countsOf (f : Tree.Function Op Ask) : Counts :=
  let c : Counts := f.body.foldl (init := {}) <| eachStmt (fun c x v =>
    let c := match x, lastOf v with
      | some x, some a => { c with defs := c.defs.insert x.decl a }
      | _, _ => c
    match v with
    | .action a => { c with
      writes := count c.writes (x.toList ++ targetsOf a)
      -- What `o.k++` writes comes from it, too.
      defs := match a with | .op (.update _ _) _ _ [t] => c.defs.insert t.decl a | _ => c.defs }
    | _ => { c with writes := count c.writes x.toList }) fun c _ => c
  let c := { c with writes := count c.writes (f.context ++ f.params.map fun p : Graph.Param => p.place) }
  let c := f.body.foldl (init := c) <| eachStmt (fun c _ v => match v with
    | .logical _ l r =>
      -- `o.k ??= v`: the left side reads what the right side writes in the end.
      match (lastOf l).bind fun a => readsAt (c.source a), lastOf r with
      | some at_, some (.load x) => match (c.defs[x.decl]?).bind writesAt with
        | some (to, _) => if at_ == to then { c with logical := c.logical.insert x.decl } else c
        | none => c
      | _, _ => c
    | _ => c) fun c _ => c
  { c with uses := f.body.foldl (init := {}) <| eachStmt (fun m x v => match v with
    | .action a => let js := c.joined x a; count m ((argsOf a).filter fun x => !js.contains x.decl)
    | _ => m) count }

/-! ## What is written down -/

/-- A value that is evaluated and not yet written down. -/
structure Waiting where
  id : Nat
  expr : Expr
  /-- What is done right before it, for its effect alone. -/
  before : List Expr := []
  /-- The name that a function has to have. Where it stands it may get another one. -/
  name : Option String := none
  /-- Whether nothing is lost when it's never evaluated. -/
  idle : Bool := false
  /-- Why it can't be given to a variable. -/
  bound : Option String := none

structure State where
  names : HashMap Nat String
  /-- A number that no variable has. -/
  free : Nat
  taken : HashSet String
  counts : Counts := {}
  /-- What can stand anywhere for a value, and as often as one likes: a literal, or a variable that doesn't change. -/
  known : HashMap Nat Expr := {}
  waiting : List Waiting := []
  /-- What is done after all that waits, and before the next value. -/
  pending : List Expr := []
  /-- The statements so far. -/
  out : Array Stmt := #[]
  /-- Within an expression there are no statements: what is evaluated for its effect alone stands before a comma. -/
  effects : Option (Array Expr) := none
  /-- The variables that are needed within an expression. They are declared before the statement. -/
  hoisted : Array String := #[]
  /-- All of these in the whole function. They can have another value each time, so that no function can capture them. -/
  loose : HashSet String := {}
  /-- The value that the question mark belongs to. -/
  head : Option Nat := none
  /-- The variables that can't be read before they are written. -/
  late : HashSet String := {}
  /-- The variables that are declared so far. -/
  declared : HashSet String := {}
  /-- The name of the cache, when the function remembers something, and the next free place in it. -/
  cache : Option (Memo.Tools × String) := none
  slots : Nat := 1
  /-- Names that should be like others: of the variables that have their values from the cache after a block, with their names within it. -/
  like : HashMap String String := {}

abbrev M := ReaderT Trees (StateT State (Except String))

def refuse {α : Type} (why : String) : M α := throw why

def freshTemporary : M String := do
  let s ← get
  let mut i := 0
  while s.taken.contains s!"t{i}" do i := i + 1
  modify fun s => { s with taken := s.taken.insert s!"t{i}" }
  return s!"t{i}"

/-- This name, or one like it when something else has it. -/
def freshLike (x : String) : M String := do
  let s ← get
  let mut y := x
  let mut i := 0
  while s.taken.contains y do
    y := s!"{x}_{i}"
    i := i + 1
  modify fun s => { s with taken := s.taken.insert y }
  return y

/-- The name of the variable with this value. A function gives its own name to one that has none. -/
def nameOf (x : Nat) (f : Option String := none) : M String := do
  match (← get).names[x]? with
  | some y => return y
  | none =>
    let y ← match f.filter Facts.Syntax.isIdentifier with
      | some f =>
        let y ← freshLike f
        modify fun s => { s with like := s.like.insert y f }
        pure y
      | none => freshTemporary
    modify fun s => { s with names := s.names.insert x y }
    return y

def isNamed (x : Nat) : M Bool := return (← get).names.contains x

def usesOf (x : Nat) : M Nat := return (← get).counts.uses.getD x 0

def isUsed : Option Place → M Bool
  | some x => return decide (0 < (← usesOf x.decl))
  | none => return false

/-- Whether a variable is written once, so that it's the same wherever it is read. -/
def isFixed (x : Nat) : M Bool := return (← get).counts.writes.getD x 0 ≤ 1

def isWithin : M Bool := return (← get).effects.isSome

def target (x : String) : Facts.Syntax.Pattern := .target (.name x)

def assigned (x : String) (e : Expr) : Expr := .assign none (target x) e

/-- The key of a property. `__proto__` means something else than `["__proto__"]`. -/
def literalKey (x : String) : Key := if x == "__proto__" then .computed (.text x) else .name x

/-- The expression, where a function without a name gets the name `gets`. Without one it gets a name that isn't known here. -/
def Waiting.here (w : Waiting) (gets : Option String := some "") : Expr :=
  let gets := if w.before.isEmpty then gets else some ""
  let e := match w.name with
    | none => w.expr
    | some x =>
      if some x == gets then w.expr
      else if x == "" then .seq [.num 0, w.expr]
      else match w.expr with
        -- A function can say its own name, when it means nothing else by that.
        | .func f => if f.arrow || !Facts.Syntax.isIdentifier x || (Tidy.occurrences f).contains x then .member (.object [.value (literalKey x) w.expr]) false (.computed (.text x))
          else .func { f with name := some x }
        | e => e
  if w.before.isEmpty then e else .seq (w.before ++ [e])

def push (st : Stmt) : M Unit := do
  if ← isWithin then refuse "a statement within an expression"
  let new := match st with
    | .decl _ ds => Scopes.boundInAll ds
    | .func f => f.name.toList
    | _ => []
  modify fun s => { s with out := s.out.push st, declared := new.foldl .insert s.declared }

/-- Writes down what is done for its effect alone. -/
def put (e : Expr) : M Unit := modify fun s => match s.effects with
  | none => { s with out := s.out.push (.expr e) }
  | some es => { s with effects := some (es.push e) }

/-- Declares a variable before the statement. -/
def hoist (x : String) : M Unit := modify fun s => { s with hoisted := s.hoisted.push x, loose := s.loose.insert x, declared := s.declared.insert x }

/-- Gives a value a variable: with a declaration, or within an expression. -/
def declare (x : String) (w : Waiting) (kind : DeclKind := .const) : M Unit := do
  if let some why := w.bound then refuse why
  w.before.forM put
  let e := { w with before := [] }.here x
  if ← isWithin then hoist x; put (assigned x e) else push (.decl kind [.slot (target x) (some e)])

/-- Everything that waits gets a variable. -/
def flush : M Unit := do
  let s ← get
  set { s with waiting := [], pending := [] }
  for w in s.waiting do
    let x ← nameOf w.id (if w.expr matches .func _ then w.name else none)
    declare x w
    modify fun s => { s with known := s.known.insert w.id (.name x) }
  s.pending.forM put

/-- Evaluated for its effect alone. When something waits, it stands before the next value. -/
def effect (e : Expr) : M Unit := do
  modify fun s => { s with pending := s.pending ++ [e] }
  if (← get).waiting.isEmpty then flush

def statement (st : Stmt) : M Unit := do flush; push st

/-- Whether an expression does nothing but give a value. -/
def isPlain : Expr → Bool
  | .name _ | .null | .bool _ | .num _ | .str _ | .unary .void (.num _) | .unary .minus (.num _) => true
  | _ => false

/-- The values of some operands, which are evaluated one after the other, and right before what uses them. What is done before the first one is done before the whole. -/
def take (xs : List Nat) (bound : Bool := false) : M (List Waiting) := do
  let s ← get
  let waits (x : Nat) : Bool := s.waiting.any (·.id == x)
  let here := xs.filter waits
  let (others, last) := s.waiting.splitAt (s.waiting.length - here.length)
  -- The operands after the last one that waits. What is pending can stand before the first of them.
  let first := xs.length - (xs.reverse.takeWhile (!waits ·)).length
  let fits := last.map (·.id) == here && (here.isEmpty || s.pending.isEmpty || first < xs.length)
  if !fits then flush else if let w :: _ := last then set { s with waiting := others, pending := w.before }
  let ws ← xs.zipIdx.mapM fun (x, i) => do
    let t ← get
    let w : Waiting ← match if fits then last.find? (·.id == x) else none, t.known[x]?, t.names[x]? with
      | some w, _, _ => pure (if here.head? == some x then { w with before := [] } else w)
      | none, some e, _ => pure { id := x, expr := e, idle := true }
      | none, none, some n => pure { id := x, expr := .name n, idle := true }
      | none, none, none => refuse "a value that isn't there"
    if !bound then if let some why := w.bound then refuse why
    return if fits && !here.isEmpty && i == first then { w with before := s.pending } else w
  -- An operand that doesn't wait is a name or a constant. What is done before the one after it can write that name, so it's done before both.
  let isMethod (x : Nat) : Bool := s.counts.defs[x]? matches some (.op (.objectMethod ..) ..)
  let attach (before : List Expr) : List Waiting → M (List Waiting)
    | w :: ws => if !before.isEmpty && isMethod w.id then refuse "something that is done right before a method" else return { w with before } :: ws
    | [] => return []
  let mut done : List Waiting := []
  let mut before : List Expr := []
  for (w, x) in (ws.zip xs).reverse do
    if waits x then
      done ← attach before done
      before := w.before
    else before := w.before ++ before
    done := { w with before := [] } :: done
  attach before done

def takeOne (x : Nat) (bound : Bool := false) : M Waiting := do
  match ← take [x] bound with
  | [w] => return w
  | _ => refuse "one operand"

/-- The value of an instruction, for whoever uses it. -/
def gives (x : Option Place) (e : Expr) (name : Option String := none) (idle : Bool := isPlain e) (bound : Option String := none) : M Unit := do
  let w : Waiting := { id := 0, expr := e, name }
  let unused : M Unit := if idle then pure () else
    match e, name with
    -- A function that nobody uses has its name from a variable.
    | .func _, some m => if Facts.Syntax.isIdentifier m then do
        if ← isWithin then effect w.here else flush; declare (← freshLike m) w
      else effect w.here
    | _, _ => effect w.here
  match x with
  | none => unused
  | some x =>
    let w : Waiting := { id := x.decl, expr := e, name, idle, bound }
    if ← isNamed x.decl then
      flush
      declare (← nameOf x.decl) w (if ← isFixed x.decl then .const else .let_)
    else match ← usesOf x.decl with
      | 0 => unused
      | 1 => modify fun s => { s with waiting := s.waiting ++ [{ w with before := s.pending }], pending := [] }
      | _ =>
        let n ← nameOf x.decl (if e matches .func _ then name else none)
        if (← get).waiting.isEmpty then flush; declare n w
        else
          if let some why := bound then refuse why
          hoist n
          effect (assigned n (w.here n))
        modify fun s => { s with known := s.known.insert x.decl (.name n) }

/-- A value that can stand anywhere. -/
def isKnown (x : Option Place) (e : Expr) : M Unit := do
  if let some x := x then
    if ← isNamed x.decl then gives (some x) e else modify fun s => { s with known := s.known.insert x.decl e }

/-! ## Parts of expressions -/

/-- A number as its literal. -/
def number (x : NumberLit) : Expr :=
  let positive (n d : Nat) : Expr := .num (if d == 1 then Float.ofNat n else (Float.ofNat n).scaleB (-(d.log2 : Int)))
  match x with
  | .nan => .binary .div (.num 0) (.num 0)
  | .infinity false => .binary .div (.num 1) (.num 0)
  | .infinity true => .binary .div (.unary .minus (.num 1)) (.num 0)
  | .negativeZero => .unary .minus (.num 0)
  | .rational (.ofNat n) d => positive n d
  | .rational (.negSucc n) d => .unary .minus (positive (n + 1) d)

def primitive : Primitive → Expr
  | .undefined => .undefined
  | .null => .null
  | .boolean b => .bool b
  | .number x => number x
  | .string s => .str s.units

def binaryOp : BinaryOperator → BinaryOp
  | .add => .add | .subtract => .sub | .multiply => .mul | .divide => .div | .remainder => .rem | .power => .exp | .leftShift => .shl | .rightShift => .sar | .rightShiftZero => .shr
  | .and => .bitAnd | .or => .bitOr | .xor => .bitXor | .less => .lt | .greater => .gt | .lessEqual => .le | .greaterEqual => .ge | .equal => .eq | .notEqual => .ne | .same => .same
  | .notSame => .notSame | .in => .isIn | .instanceof => .instanceOf

/-- Operators of which only two or more in a row mean something together (`+=` has one, `<` none). -/
def canAssign : BinaryOp → Bool
  | .lt | .gt | .le | .ge | .instanceOf | .isIn | .eq | .ne | .same | .notSame => false
  | _ => true

def logicalOp : Ask → M BinaryOp
  | .falsehood => return .and
  | .truth => return .or
  | .present => return .coalesce
  | _ => refuse "a question that has no operator"

def propertyName : ReactCompiler.Property → String
  | .name x => x
  | .index i => toString i

def memberKey : ReactCompiler.Property → Key
  | .name x => .name x
  | .index i => .computed (.num (Float.ofNat i))

def items : List Code.Item → List Waiting → List Facts.Syntax.Item
  | .hole :: is, ws => .hole :: items is ws
  | .one :: is, w :: ws => .expr w.here :: items is ws
  | .spread :: is, w :: ws => .spread w.here :: items is ws
  | _, _ => []

/-- The members of an object literal. -/
def members : List Member → List Waiting → M (List Facts.Syntax.Property)
  | .named p :: ms, w :: ws => return .value (.name (propertyName p)) (w.here (propertyName p)) :: (← members ms ws)
  | .plain p :: ms, w :: ws => return .value (literalKey (propertyName p)) (w.here (propertyName p)) :: (← members ms ws)
  | .computed :: ms, k :: w :: ws => return .value (.computed k.here) (w.here none) :: (← members ms ws)
  | .method p :: ms, { expr := .func f, .. } :: ws => return .method (literalKey (propertyName p)) .method f :: (← members ms ws)
  | .computedMethod :: ms, k :: { expr := .func f, .. } :: ws => return .method (.computed k.here) .method f :: (← members ms ws)
  | .spread :: ms, w :: ws => return .spread w.here :: (← members ms ws)
  | [], _ => return []
  | _, _ => refuse "a member without its value"

/-- How many operands a member has. -/
def width : Member → Nat
  | .computed | .computedMethod => 2
  | _ => 1

def pattern (p : Code.Pattern) (ns : List String) : Facts.Syntax.Pattern := match p with
  | .object names rest => .object ((names.zip ns).map fun (k, n) => .mk (literalKey (propertyName k)) (target n) none) (if rest then ns.getLast?.map target else none)
  | .array is => let (ps, r) := go is ns; .array ps r
where
  go : List Code.Item → List String → List Slot × Option Facts.Syntax.Pattern
    | .hole :: is, ns => let (ps, r) := go is ns; (.hole :: ps, r)
    | .one :: is, n :: ns => let (ps, r) := go is ns; (.slot (target n) none :: ps, r)
    | .spread :: _, n :: _ => ([], some (target n))
    | _, _ => ([], none)

/-- Whether the question mark of a chain belongs to this value. -/
def isHead (x : Nat) : M Bool := return (← get).head == some x

mutual

/-- The instructions of a list, one after the other. -/
partial def instrs : List (Tree.Instr Op Ask) → M Unit
  | [] => return ()
  | i :: is => do
    match i.value, is with
    | .action (.op (.update isPrefix increments) [v] _ [t]), j :: js =>
      if t.decl == v.decl then instr i; instrs is
      else
        -- `o.k++` is three instructions: the value is read, changed, and written.
        let w ← takeOne v.decl
        let counts := (← get).counts
        let isStore := match j.value with | .action a => (writesAt a).any fun p => p.2 == t.decl && counts.origin t.decl == some p.1 | _ => false
        unless isStore && w.expr matches .member .. do refuse "++ of something that isn't written"
        gives i.lvalue (.update isPrefix increments w.expr)
        instrs js
    | _, _ => instr i; instrs is

partial def instr (i : Tree.Instr Op Ask) : M Unit := do
  match ownParts i, i.value with
  | some is, _ => instrs is
  | none, .action a => action i.lvalue a
  | none, v => let w ← value v; gives i.lvalue w.expr w.name w.idle w.bound

partial def action (x : Option Place) : Action Op → M Unit
  | .load y => do
    let waits := (← get).waiting.any (·.id == y.decl)
    let w ← takeOne y.decl (bound := true)
    if !waits && ((← get).known.contains y.decl || (← isFixed y.decl)) then isKnown x w.expr else gives x w.expr w.name w.idle w.bound
  | .declare _ y => do
    flush
    let n ← nameOf y.decl
    if ← isWithin then declare n { id := y.decl, expr := .undefined } else push (.decl .let_ [.slot (target n) none])
    isKnown x .undefined
  | .store kind y v => do write x kind y.decl (← takeOne v.decl) (← isFixed y.decl)
  | .op o args kind targets => op x o args kind targets

/-- Writes a variable, or declares it. -/
partial def write (x : Option Place) (kind : Kind) (y : Nat) (w : Waiting) (isFixed : Bool) : M Unit := do
  let n ← nameOf y
  if kind == .reassign then gives x (assigned n (w.here n))
  else if ← isWithin then
    hoist n
    gives x (assigned n (w.here n))
  else
    flush
    let isLet := !isFixed || kind == .let
    match kind, w with
    | .function, { expr := .func f, name := some m, .. } => if f.arrow || m != n then declare n w (if isLet then .let_ else .const) else push (.func { f with name := some n })
    | _, _ => declare n w (if isLet then .let_ else .const)
    if ← isUsed x then if isFixed then isKnown x (.name n) else gives x (.name n)

partial def op (x : Option Place) (o : Op) (args : List Place) (kind : Kind) (targets : List Place) : M Unit := do
  let ids := args.map (·.decl)
  let counts := (← get).counts
  let joined := counts.joined x (.op o args kind targets)
  let wrong {α : Type} : M α := refuse "an instruction with other operands"
  /- All operands that are written down here. A key and the operand of `typeof` have to stand in their place. -/
  let all := take (ids.filter (!joined.contains ·)) (bound := o matches .object _ | .extend _ | .unary .typeof)
  /- `o.k = v`, or the part of `o.k += v` and `o.k ??= v` that another instruction has begun. -/
  let store (make : List Waiting → Option (Expr × Waiting)) : M Unit := do
    let ws ← all
    match joined, ws with
    | [], ws => match make ws with
      | some (to, v) => gives x (.assign none (.target to) v.here)
      | none => wrong
    | _ :: _, [v] =>
      if x.any (counts.logical.contains ·.decl) then gives x v.expr v.name
      else match v.expr with
        | .binary op to@(.member ..) e => if canAssign op then gives x (.assign (some op) (.target to) e) else refuse "an operator that can't assign"
        | _ => refuse "a property that is read before something else is done"
    | _, _ => wrong
  match o, ids with
  | .primitive p, _ => isKnown x (primitive p)
  | .jsxText t, _ => isKnown x (.str t.units)
  | .regExp p f, _ => gives x (.regex (0x2F :: p.units ++ 0x2F :: f.units))
  | .binary op, _ => match ← all with
    | [a, b] => gives x (.binary (binaryOp op) a.here b.here)
    | _ => wrong
  | .unary op, _ => match op, ← all with
    | .plus, [a] => gives x (.unary .plus a.here)
    | .minus, [a] => gives x (.unary .minus a.here)
    | .not, [a] => gives x (.unary .not a.here)
    | .complement, [a] => gives x (.unary .bitNot a.here)
    | .typeof, [a] => gives x (.unary .typeof a.here)
    | .void, [a] => gives x (.unary .void a.here)
    | _, _ => refuse "a value as a Number or a BigInt"
  | .typeCast, _ => match ← all with
    | [a] => gives x a.expr a.name
    | _ => wrong
  | .toKey, _ | .getProperties, _ => match ← all with
    | [a] => gives x a.here (idle := false) (bound := some "a key that becomes text before something else is done")
    | _ => wrong
  | .call is, f :: _ =>
    let opt ← isHead f
    match ← all with
    | f :: ws => gives x (.call (called f.here) opt (items is ws))
    | _ => wrong
  | .methodCall is, _ :: f :: _ =>
    let opt ← isHead f
    match joined, ← all with
    | _ :: _, f :: ws => if f.expr matches .member .. then gives x (.call f.expr opt (items is ws)) else refuse "a method that is read before something else is done"
    | _, _ => refuse "a method of something else"
  | .new is, _ => match ← all with
    | c :: ws => gives x (.new c.here (items is ws))
    | _ => wrong
  | .jsx via (.builtin tag) ms _, _ => do gives x (← jsx via (.text tag) ms (← all))
  | .jsx via .value ms _, _ => match ← all with
    | t :: ws => gives x (← jsx via t.here ms ws)
    | _ => wrong
  | .jsxFragment via fragment ms _, _ => do gives x (← jsx via (.name fragment.name) (some ms) (← all))
  | .object ms, _ => gives x (.object (← members ms (← all)))
  | .extend ms, _ => match ← all with
    | { expr := .object ps, .. } :: ws =>
      if ws.any fun w => w.expr matches .func _ && !w.before.isEmpty then refuse "something that is done before a method"
      gives x (.object (ps ++ (← members ms ws)))
    | _ => refuse "an object literal in two parts"
  | .array is, _ => gives x (.array (items is (← all)))
  | .propertyLoad p, [o] =>
    let opt ← isHead o
    gives x (.member (← takeOne o).here opt (memberKey p))
  | .computedLoad, [o, _] | .loadForUpdate, [o, _] =>
    let opt ← isHead o
    match ← all with
    | [a, b] => gives x (.member a.here opt (.computed b.here))
    | _ => wrong
  | .propertyStore p, [_, _] => store fun | [a, b] => some (.member a.here false (memberKey p), b) | _ => none
  | .computedStore, [_, _, _] => store fun | [a, b, c] => some (.member a.here false (.computed b.here), c) | _ => none
  | .propertyDelete p, _ => match ← all with
    | [a] => gives x (.unary .delete (.member a.here false (memberKey p)))
    | _ => wrong
  | .computedDelete, _ => match ← all with
    | [a, b] => gives x (.unary .delete (.member a.here false (.computed b.here)))
    | _ => wrong
  | .loadGlobal g quiet, _ => gives x (.name g.name) (idle := quiet) (bound := if quiet then some "typeof of a variable that may not be there" else none)
  | .storeGlobal n, _ => match ← all with
    | [a] => gives x (assigned n (a.here n))
    | _ => wrong
  | .function fn shape, _ => gives x (← function fn shape ids) (name := some (Source.toText shape.name.units))
  | .objectMethod fn shape, _ => gives x (← function fn shape ids)
  | .template qs, _ =>
    let some texts := qs.mapM (·.cooked) | refuse "a template with a wrong escape"
    gives x (.template (texts.map (·.units)) ((← all).map fun w => match w.expr with | .template [[], []] [e] => { w with expr := e }.here | _ => w.here))
  | .toText, _ => match ← all with
    | [a] => gives x (.template [[], []] [a.here])
    | _ => wrong
  | .update isPrefix increments, [y] => match targets with
    | [t] => if t.decl == y then gives x (.update isPrefix increments (.name (← nameOf y))) else refuse "++ of something that isn't written"
    | _ => wrong
  | .declareContext hoisted, _ =>
    let some x := x | wrong
    flush
    let n ← nameOf x.decl
    if hoisted then modify fun s => { s with late := s.late.insert n } else push (.decl .let_ [.slot (target n) none])
    modify fun s => { s with known := s.known.insert x.decl (.name n) }
  -- It can be read too early, which has to be seen.
  | .loadContext, [y] => gives x (.name (← nameOf y)) (idle := false)
  | .storeContext declares, [y, v] => write x (if declares then kind else .reassign) y (← takeOne v) false
  | .updateContext isPrefix increments, [y] => gives x (.update isPrefix increments (.name (← nameOf y)))
  | .destructure p, _ => match ← all with
    | [w] =>
      let before := (← get).names
      let fresh := (targets.filter fun t => !before.contains t.decl).map (·.decl)
      let ns ← targets.mapM (nameOf ·.decl)
      let isExpression := (← isWithin) || !(← get).waiting.isEmpty
      -- A pattern that writes only temporaries declares them.
      let kind := if kind == .reassign && !isExpression && !(← isUsed x) && !targets.isEmpty && fresh.length == targets.length then Kind.const else kind
      if kind == .reassign || (← isWithin) then
        -- What isn't a variable of the source is declared before.
        ((if kind == .reassign then (targets.zip ns).filterMap fun (t, n) => if fresh.contains t.decl then some n else none else ns)).forM hoist
        gives x (.assign none (pattern p ns) w.here)
      else
        if ← isUsed x then refuse "the value of a declaration"
        flush
        push (.decl (if (← targets.allM (isFixed ·.decl)) && kind != .let then .const else .let_) [.slot (pattern p ns) (some w.here)])
    | _ => wrong
  | .startMemoize .., _ | .finishMemoize _, _ => pure ()
  | .debugger, _ => statement .debugger
  | .metaProperty .., _ => gives x .importMeta
  | .await, _ => match ← all with
    | [a] => gives x (.await a.here)
    | _ => wrong
  | .getIterator, _ | .iteratorNext, _ | .iteratorClose, _ | .nextPropertyOf, _ => refuse "an iterator outside of a loop"
  | .taggedTemplate _, _ => refuse "a tagged template"
  | .unsupported what, _ => refuse what
  | .call _, _ | .methodCall _, _ | .propertyLoad _, _ | .computedLoad, _ | .loadForUpdate, _ | .propertyStore _, _ | .computedStore, _ | .update _ _, _ | .loadContext, _
  | .storeContext _, _ | .updateContext _ _, _ => wrong
where
  /-- `(0, o.f)()` calls `o.f` without `o`, and so does `(0, eval)("x")` without the variables here. -/
  called (f : Expr) : Expr := match f with
    | .member .. | .name "eval" | .chain _ => .seq [.num 0, f]
    | f => f

partial def jsx (via : Global) (tag : Expr) (ms : Option (List Member)) (ws : List Waiting) : M Expr := do
  let (props, ws) ← match ms, ws with
    | some ms, ws => pure (Expr.object (← members ms ws), ws.drop ((ms.map width).sum))
    | none, o :: ws => pure (o.here, ws)
    | none, [] => refuse "jsx without props"
  return .call (.name via.name) false ([.expr tag, .expr props] ++ ws.map (.expr ·.here))

/-- A function expression. What the function captures has the names within it that it has here. -/
partial def function (fn : Fn) (shape : FunctionShape) (captured : List Nat) : M Expr := do
  let some f := (← read)[fn]? | refuse s!"function {fn} isn't there"
  if (← get).waiting.any fun w => captured.contains w.id then flush
  let before ← get
  let mut names := before.names
  let mut known := {}
  for (x, y) in f.context.zip captured do
    match before.known[y]?, before.names[y]? with
    | some e, _ => known := known.insert x.decl e
    | none, some n => names := names.insert x.decl n
    | none, none => refuse "a captured value that isn't there"
    if (match before.known[y]?, before.names[y]? with | some (.name n), _ | none, some n => before.loose.contains n | _, _ => false) then
      refuse "a function that captures a variable that is made within an expression"
  let (g, after) ← ((body f shape known).run (← read)).run { before with names, cache := none }
  modify fun s => { s with taken := after.taken, late := after.late, like := after.like }
  -- A function keeps what it captures, also when nothing in it is done with that any more. Code that never runs says so.
  let has := Tidy.occurrences g
  let kept : List String := captured.filterMap fun y => match (before.known[y]? : Option Expr), before.names[y]? with
    | some (Expr.name n), _ | none, some n => if has.contains n then none else some n
    | _, _ => none
  if kept.isEmpty then return .func g
  let ends := g.body.getLast?.any fun | .return_ _ | .throw _ => true | _ => false
  return .func { g with body := g.body ++ (if ends then [] else [.return_ none]) ++ [.expr (match kept with | [n] => .name n | ns => .seq (ns.map .name))] }

partial def body (f : Tree.Function Op Ask) (shape : FunctionShape) (known : HashMap Nat Expr := {}) : M Func := do
  modify fun s => { names := s.names, free := s.free, taken := s.taken, late := s.late, loose := s.loose, known, counts := countsOf f, cache := s.cache, slots := s.slots, like := s.like }
  let params ← f.params.mapM fun p => return (p.rest, ← nameOf p.place.decl)
  modify fun s => { s with declared := (params.map (·.2)).foldl .insert s.declared }
  -- The parameters before the first one with a default are the property `length`.
  let slots := (params.filter (!·.1)).zipIdx.map fun ((_, x), i) => Slot.slot (target x) (if i == shape.length then some .undefined else none)
  let ss ← statements f.body
  return { name := none, arrow := shape.form == .arrow, async := f.async, generator := f.generator, params := slots, rest := (params.find? (·.1)).map fun p => target p.2,
           body := f.directives.map (fun d => Stmt.directive (Source.ofString d)) ++ dropReturn ss }
where
  dropReturn (ss : List Stmt) : List Stmt := match ss.getLast? with
    | some (.return_ none) => ss.dropLast
    | _ => ss

/-- A list of statements of its own. -/
partial def statements (ss : List (Tree.Stmt Op Ask)) : M (List Stmt) := do
  flush
  let before ← get
  set { before with out := #[], effects := none, hoisted := #[] }
  stmts ss
  flush
  let after ← get
  set { after with out := before.out, effects := before.effects, hoisted := before.hoisted }
  return (after.hoisted.toList.eraseDups.map fun x => .decl .let_ [.slot (target x) none]) ++ after.out.toList

partial def stmts (ss : List (Tree.Stmt Op Ask)) : M Unit := do
  let (is, rest) := ss.span fun | .instr _ => true | _ => false
  instrs (is.filterMap fun | .instr i => some i | _ => none)
  match rest with
  | [] => return ()
  | s :: rest =>
    match s with
    | .instr _ => pure ()
    | .prunedScope s body =>
      if (← get).cache.isNone then stmts body
      else
        flush
        push (Memo.mark true s.id)
        stmts body
        flush
        push (Memo.mark false s.id)
    | .scope s body => scope s body
    | .terminal t label _ _ => terminal t (label.bind fun l => if l.implicit then none else some l.id)
    stmts rest

/-- A block that is remembered (`Code/Memo.lean`). -/
partial def scope (s : Scope Ask) (body : List (Tree.Stmt Op Ask)) : M Unit := do
  let some (tools, cache) := (← get).cache | refuse "a block of a function without a cache"
  flush
  let nameOfValue (x : Nat) : M (Option String) := do
    let t ← get
    if t.counts.defs[x]? matches some (.op (.declareContext _) ..) then refuse "a block that reads or gives a variable with a place of its own"
    match t.known[x]?, t.names[x]? with
    | some (.name n), _ | none, some n => return some n
    | some _, _ => return none
    | none, none => refuse "a block that reads or gives a value that isn't there"
  let dependencies ← s.dependencies.filterMapM fun d => if d.path.isEmpty then nameOfValue d.place.decl else refuse "a block that depends on a path"
  let first := (← get).slots
  let before := (← get).declared
  let inside ← statements body
  let after := (← get).declared
  let mut gives : List (String × Option String) := []
  let mut lets : List String := []
  for x in (s.declarations.map (·.1.decl) ++ s.reassignments.map (·.decl)).eraseDups do
    if let some n ← nameOfValue x then
      -- Another name for a variable from outside is as good after the block.
      if before.contains n && (← get).names[x]? != some n then continue
      let outer ← match gives.lookup n with
        | some outer => pure outer
        | none =>
          let outer ← if before.contains n then pure none else some <$> freshLike n
          gives := gives ++ [(n, outer)]
          unless after.contains n do lets := lets ++ [n]
          pure outer
      -- After the block it has another name, since a name in a block can't be seen from outside.
      if let some y := outer then modify fun t => { t with names := t.names.insert x y, known := t.known.insert x (.name y), like := t.like.insert y n }
  let b : Memo.Block := { first, dependencies := dependencies.eraseDups, gives, body := lets.map (fun x => .decl .let_ [.slot (target x) none]) ++ inside }
  modify fun t => { t with slots := t.slots + b.size }
  (b.print tools cache).forM push
  if let some r := s.earlyReturn then terminal (.if r.ask r.test [.terminal (.return r.value) none 0 r.loc] none) none

/-- The value of something that is evaluated now. -/
partial def value : Tree.Value Op Ask → M Waiting
  | .action a => valueOf a
  | .sequence is v => do instrs is; value v
  | .logical ask l r => do
    free [r]
    let a ← value l
    let b ← apart r
    let counts := (← get).counts
    let isStore := match lastOf r with | some (.load x) => counts.logical.contains x.decl | _ => false
    if isStore then
      unless a.expr matches .member .. do refuse "a property that is read before something else is done"
      return { id := 0, expr := .assign (some (← logicalOp ask)) (.target a.expr) b.here }
    return { id := 0, expr := .binary (← logicalOp ask) a.here b.here }
  | .conditional ask c y n => do
    free [y, n]
    let t ← value c
    let a ← apart y
    let b ← apart n
    match ask with
    | .truth => return { id := 0, expr := .cond t.here a.here b.here }
    | .falsehood => return { id := 0, expr := .cond t.here b.here a.here }
    | _ => refuse "a question that has no operator"
  | v@(.optional ..) => return { id := 0, expr := .chain (← chain v) }

/-- What these use and still waits gets a variable: it's evaluated whether they are or not. -/
partial def free (vs : List (Tree.Value Op Ask)) : M Unit := do
  let used := vs.foldl (eachValue (fun xs _ v => match v with | .action a => xs ++ (argsOf a).map (·.decl) | _ => xs) none) []
  if (← get).waiting.any fun w => used.contains w.id then flush

/-- A part of `a?.b.c`. -/
partial def chain : Tree.Value Op Ask → M Expr
  | .optional opt _ object rest => do
    let some o := object.lvalue | refuse "a chain without an object"
    free [rest]
    let rec inner : Tree.Value Op Ask → M Waiting
      | .sequence is v => do instrs is; inner v
      | v@(.optional ..) => do return { id := o.decl, expr := ← chain v }
      | v => value v
    let w ← match ownParts object with
      | some is => do instrs is; takeOne o.decl
      | none => inner object.value
    let mut waiting : List Waiting := [{ w with id := o.decl, before := [] }]
    let mut known := (← get).known
    if 1 < (← usesOf o.decl) then
      if w.idle && isPlain w.expr then
        known := known.insert o.decl w.expr
        waiting := []
      else
        let n ← nameOf o.decl
        hoist n
        waiting := [{ id := o.decl, expr := assigned n (w.here n) }]
        known := known.insert o.decl (.name n)
    -- All of the rest is only done when there is an object. So nothing of it can go anywhere else.
    let before ← get
    set { before with head := if opt then some o.decl else none, waiting, pending := [], effects := some #[], known }
    let e ← value rest
    let after ← get
    unless after.waiting.isEmpty && after.pending.isEmpty && (after.effects.getD #[]).isEmpty do refuse "a part of a chain that needs a variable"
    set { after with head := before.head, waiting := before.waiting, pending := before.pending, effects := before.effects }
    return e.expr
  | v => return (← value v).expr

/-- The value of an instruction that has no variable. -/
partial def valueOf (a : Action Op) : M Waiting := do
  let x : Place := { id := (← get).free }
  modify fun s => { s with counts := { s.counts with uses := s.counts.uses.insert x.id 1 }, known := s.known.erase x.id }
  action (some x) a
  takeOne x.id

/-- A part that is only evaluated sometimes, or more than once. -/
partial def apart (v : Tree.Value Op Ask) : M Waiting := do
  let before ← get
  set { before with effects := some #[], waiting := [], pending := [] }
  let w ← value v
  let after ← get
  unless after.waiting.isEmpty do refuse "a value of a part that is used outside of it"
  set { after with effects := before.effects, waiting := before.waiting, pending := before.pending }
  return match (after.effects.getD #[]).toList ++ after.pending with
    | [] => w
    | es => { w with expr := .seq (es ++ [w.here]), name := none }

partial def truth (ask : Ask) (e : Expr) : M Expr := match ask with
  | .truth => return e
  | .falsehood => return .unary .not e
  | .always => return .bool true
  | _ => refuse "a question that has no operator"

partial def terminal (t : Tree.Terminal Op Ask) (label : Option Nat) : M Unit := do
  let labeled (s : Stmt) : M Unit := statement (match label with
    | some l => .labelled s!"bb{l}" s
    | none => s)
  match t with
  | .break _ .implicit | .continue _ .implicit => return ()
  | .break l .labeled => statement (.break_ (some s!"bb{l}"))
  | .break _ .unlabeled => statement (.break_ none)
  | .continue l .labeled => statement (.continue_ (some s!"bb{l}"))
  | .continue _ .unlabeled => statement (.continue_ none)
  | .return x =>
    let e := (← takeOne x.decl).here
    statement (.return_ (if e matches .unary .void (.num _) then none else some e))
  | .throw x => statement (.throw (← takeOne x.decl).here)
  | .if ask x yes no =>
    let e ← truth ask (← takeOne x.decl).here
    let yes ← statements yes
    let no ← statements (no.getD [])
    labeled (.if_ e (.block yes) (if no.isEmpty then none else some (.block no)))
  | .switch _ x cases =>
    match ← take (x.decl :: cases.flatMap fun c => c.test.toList.map (·.decl)) with
    | [] => refuse "a switch without a value"
    | e :: tests =>
      unless tests.all (isPlain ·.expr) do refuse "a case that isn't a plain value"
      let mut tests := tests
      let mut made := []
      for c in cases do
        let test ← match c.test, tests with
          | some _, t :: ts => tests := ts; pure (some t.here)
          | _, _ => pure none
        let body ← statements c.body
        made := made ++ [⟨test, if body.isEmpty then [] else [.block body]⟩]
      labeled (.switch e.here made)
  | .label body => labeled (.block (← statements body))
  | .while ask c body =>
    flush
    let c ← truth ask (← apart c).here
    labeled (.while_ c (.block (← statements body)))
  | .doWhile body ask c =>
    flush
    let ss ← statements body
    labeled (.doWhile (.block ss) (← truth ask (← apart c).here))
  | .for init ask c update body =>
    flush
    let start ← forInit init
    let c ← truth ask (← apart c).here
    let update ← update.mapM fun v => return (← apart v).here
    labeled (.for_ start (some c) update (.block (← statements body)))
  | .forOf .. => refuse "for-of"
  | .forIn _ init body => match init with
    | .sequence [⟨_, some y, .action (.op .nextPropertyOf [over] _ [x]), _⟩] (.action (.load y')) =>
      unless y.decl == y'.decl do refuse "a loop over something else"
      let e := (← takeOne over.decl (bound := true)).here
      flush
      let (start, body) ← forVariable x body
      labeled (.forIn start e (.block (← statements body)))
    | _ => refuse "a loop over something else"
  | .try body x handler =>
    flush
    let ss ← statements body
    match x with
    | none => labeled (.try_ ss (some ⟨none, ← statements handler⟩) none)
    | some x => match ← forVariable x handler with
      | (.decl _ p _, handler) => labeled (.try_ ss (some ⟨if ← isUsed (some x) then some p else none, ← statements handler⟩) none)
      | (.assign _, _) => refuse "a catch that writes another variable"

/-- The variable that gets each value of a loop, or what was thrown. Often the first thing to be done with it is that it's given to a variable of the source, which can stand there then. -/
partial def forVariable (x : Place) (body : List (Tree.Stmt Op Ask)) : M (ForStart × List (Tree.Stmt Op Ask)) := do
  if let .instr ⟨_, l, .action (.store kind y v), _⟩ :: rest := body then
    if v.decl == x.decl && (← usesOf x.decl) == 1 && !(← isUsed l) then
      let n ← nameOf y.decl
      if kind == .reassign then return (.assign (target n), rest)
      return (.decl (if ← isFixed y.decl then .const else .let_) (target n) none, rest)
  return (.decl .const (target (← nameOf x.decl)) none, body)

/-- The first part of a `for`: declarations, or an expression. -/
partial def forInit (v : Tree.Value Op Ask) : M (Option Stmt) := do
  let before ← get
  set { before with out := #[], effects := none }
  let e := (← value v).here
  flush
  let after ← get
  set { after with out := before.out, effects := before.effects, hoisted := before.hoisted ++ after.hoisted }
  match after.out.toList with
  | [] => return if isPlain e then none else some (.expr e)
  | ss =>
    let isDeclaration := ss.all fun | .decl .. => true | _ => false
    if isDeclaration && isPlain e then return some (.decl .let_ (ss.flatMap fun | .decl _ ds => ds | _ => []))
    let es ← ss.mapM fun
      | .expr e => return [e]
      | .decl _ ds => ds.mapM fun
        | .slot p (some e) => do
          modify fun s => { s with hoisted := s.hoisted ++ (Scopes.boundIn p).toArray }
          return .assign none p e
        | _ => refuse "the first part of a for"
      | _ => refuse "the first part of a for"
    return some (.expr (.seq (es.flatten ++ if isPlain e then [] else [e])))

end

/-! ## Where the variables are declared

A variable is declared where it is written first. When it's used outside of that block, too, the declaration goes further out. -/

/-- The blocks around a place, from the outside to the inside. -/
abbrev Path := List Nat

def common : Path → Path → Path
  | a :: as, b :: bs => if a == b then a :: common as bs else []
  | _, _ => []

structure Seen where
  next : Nat := 0
  /-- The innermost block that has all uses of a variable. -/
  around : HashMap String Path := {}
  /-- The block that declares it. -/
  declared : HashMap String Path := {}
  /-- The variables that are used in a function within the one that declares them. -/
  captured : HashSet String := {}

abbrev Look := ReaderT (HashSet String) (StateM Seen)

/-- A use of a variable. What was declared outside of this function is captured here. -/
def saw (path : Path) (x : String) : Look Unit := do
  if !(← read).contains x && (← get).declared.contains x then modify fun s => { s with captured := s.captured.insert x }
  modify fun s => { s with around := s.around.insert x (match s.around[x]? with | some p => common p path | none => path) }

/-- A block within `path`. -/
def inner (path : Path) : Look Path := modifyGet fun s => (path ++ [s.next], { s with next := s.next + 1 })

/-- The names that a function declares itself. -/
partial def ownNames (f : Func) : HashSet String :=
  let visit (_ : Unit) : Visit (StateM (HashSet String)) := go ()
  (((visit ()).func f).run (.ofList (Scopes.boundInAll f.params ++ f.rest.elim [] Scopes.boundIn))).2
where
  go (_ : Unit) : Visit (StateM (HashSet String)) := {
    expr := fun e => match e with
      | .func _ | .class_ _ => return e
      | .object ps => (go ()).objectWith pure ps
      | e => (go ()).inExpr e
    stmt := fun s => do
      match s with
      | .func f => f.name.forM fun x => modify (·.insert x); return s
      | .decl _ ds => modify fun m => (Scopes.boundInAll ds).foldl .insert m; (go ()).inStmt s
      | .forIn (.decl _ p _) _ _ | .forOf _ (.decl _ p _) _ _ => modify fun m => (Scopes.boundIn p).foldl .insert m; (go ()).inStmt s
      | .try_ _ (some ⟨some p, _⟩) _ => modify fun m => (Scopes.boundIn p).foldl .insert m; (go ()).inStmt s
      | s => (go ()).inStmt s
    stmts := fun ss => ss.mapM (go ()).stmt
    target := fun e => match e with | .name _ => return e | e => (go ()).inExpr e }

mutual
partial def lookVisit (path : Path) : Visit Look where
  expr e := do
    match e with
    | .name x => saw path x; return e
    | .func f => return .func (← lookFunc path f)
    | .object ps => (lookVisit path).objectWith (lookFunc path) ps
    | e => (lookVisit path).inExpr e
  stmt s := look path s
  stmts ss := do let p ← inner path; ss.mapM (look p)
  target e := match e with
    | .name x => do saw path x; return e
    | e => (lookVisit path).inExpr e

partial def lookFunc (path : Path) (f : Func) : Look Func := do
  let p ← inner path
  let v := lookVisit p
  withReader (fun _ => ownNames f) do return { f with params := ← v.slots f.params, rest := ← v.patternMaybe f.rest, body := ← f.body.mapM (look p) }

partial def look (path : Path) (s : Stmt) : Look Stmt := do
  let declares (path : Path) (xs : List String) : Look Unit := xs.forM fun x => modify fun s => { s with declared := s.declared.insert x path }
  match s with
  | .func f =>
    if let some x := f.name then declares path [x]; saw path x
    return .func (← lookFunc path f)
  | .decl _ ds => declares path (Scopes.boundInAll ds); (lookVisit path).inStmt s
  | .for_ start test step body =>
    let p ← inner path
    let v := lookVisit p
    let start ← start.mapM fun
      | .decl k ds => do declares p (Scopes.boundInAll ds); return .decl k (← v.slots ds)
      | s => v.inStmt s
    return .for_ start (← maybe v.expr test) (← maybe v.expr step) (← v.stmt body)
  | .forIn .. | .forOf .. | .switch .. | .try_ .. =>
    let p ← inner path
    (lookVisit p).inStmt s
  | s => (lookVisit path).inStmt s
end

mutual
/-- The same walk, which moves the declarations of `moved`. -/
partial def moveVisit (moved : HashMap String Path) (path : Path) : Visit Look where
  expr e := match e with
    | .func f => return .func (← moveFunc moved path f)
    | .object ps => (moveVisit moved path).objectWith (moveFunc moved path) ps
    | e => (moveVisit moved path).inExpr e
  stmt s := move moved path s
  stmts ss := do let p ← inner path; moveAll moved p ss
  target e := match e with
    | .name _ => return e
    | e => (moveVisit moved path).inExpr e

partial def moveFunc (moved : HashMap String Path) (path : Path) (f : Func) : Look Func := do
  let p ← inner path
  let v := moveVisit moved p
  return { f with params := ← v.slots f.params, rest := ← v.patternMaybe f.rest, body := ← moveAll moved p f.body }

partial def moveAll (moved : HashMap String Path) (path : Path) (ss : List Stmt) : Look (List Stmt) := do
  let here := (moved.toList.filter (·.2 == path)).map (·.1)
  let made ← ss.mapM (move moved path)
  if here.isEmpty then return made
  -- Right before the first statement that uses it.
  let uses (s : Stmt) (x : String) : Bool := ((((Scopes.namesVisit ()).stmt s).run {}).2).contains x
  let mut out := []
  let mut left := here.mergeSort
  for s in made do
    let now := left.filter (uses s)
    unless now.isEmpty do out := out ++ [.decl .let_ (now.map fun x => .slot (target x) none)]
    left := left.filter (!now.contains ·)
    out := out ++ [s]
  return out

partial def move (moved : HashMap String Path) (path : Path) (s : Stmt) : Look Stmt := do
  let isMoved (d : Slot) := (Scopes.boundInAll [d]).any (moved.contains ·)
  let assigns (ds : List Slot) : List Expr := ds.filterMap fun | .slot p (some e) => some (.assign none p e) | _ => none
  match s with
  | .func f => return .func (← moveFunc moved path f)
  | .decl kind ds =>
    let ds ← (moveVisit moved path).slots ds
    if ds.any isMoved then
      match assigns ds with
      | [] => return .empty
      | [e] => return .expr e
      | es => return .expr (.seq es)
    return .decl kind ds
  | .for_ start test step body =>
    let p ← inner path
    let v := moveVisit moved p
    let start ← start.mapM fun
      | .decl k ds => do
        let ds ← v.slots ds
        if ds.any isMoved then return .expr (.seq (assigns ds)) else return .decl k ds
      | s => v.inStmt s
    return .for_ start (← maybe v.expr test) (← maybe v.expr step) (← v.stmt body)
  | .forIn .. | .forOf .. | .switch .. | .try_ .. =>
    let p ← inner path
    (moveVisit moved p).inStmt s
  | s => (moveVisit moved path).inStmt s
end

/-- Each variable is declared around all its uses. `late` can't be read before they are written, which would be lost. -/
def settle (late : HashSet String) (f : Func) : Except String Func := do
  let (_, s) := ((lookFunc [] f).run {}).run {}
  let moved := s.declared.fold (init := ({} : HashMap String Path)) fun m x p => match s.around[x]? with
    | some q => if q.length < p.length then m.insert x q else m
    | none => m
  if moved.isEmpty then return f
  for (x, _) in moved.toList do
    if late.contains x then throw s!"{x} is used outside of the block that declares it, and can't be read before that"
    if s.captured.contains x then throw s!"{x} is captured and used outside of the block that declares it"
  return (((moveFunc moved [] f).run {}).run {}).1

end Codegen

/-- The names of the variables that are declared outside and that the functions use. -/
def globalsOf (fs : List (Tree.Function Op Ask)) : List String :=
  fs.flatMap fun f => f.body.foldl (init := []) <| Codegen.eachStmt (fun xs _ v => match v with
    | .action (.op (.loadGlobal g _) _ _ _) | .action (.op (.jsx g ..) _ _ _) => g.name :: xs
    | .action (.op (.jsxFragment g h ..) _ _ _) => g.name :: h.name :: xs
    | .action (.op (.storeGlobal x) _ _ _) => x :: xs
    | _ => xs) fun xs _ => xs

/-- The syntax tree of a function. `names` are those of the source: a variable keeps its own, but where that would hide another one that is used. `isShort` says whether patterns get their
defaults back, and variables the names that they have in the source (`Code/Tidy.lean`). With `tools` it can remember blocks. -/
def codegen (functions : List (Fn × Tree.Function Op Ask)) (main : Fn) (names : List (Nat × String)) (variables : Variables) (shape : FunctionShape) (name : Option String) (isShort : Bool := true)
    (tools : Option Memo.Tools := none) : Except String Func := do
  let some f := functions.lookup main | throw "no function"
  let globals : HashSet String := .ofList (globalsOf (functions.map (·.2)) ++ name.toList ++ tools.elim [] fun t => [t.cache, t.changed])
  -- A variable that the passes have dropped leaves its name to others.
  let there : HashSet Nat := functions.foldl (init := {}) fun s (_, f) => let c := Codegen.countsOf f; (c.uses.keys ++ c.writes.keys).foldl .insert s
  let names := names.filter fun (i, _) => there.contains i
  let given := names
  let (taken, names) := names.foldl (init := (globals, ({} : HashMap Nat String))) fun (taken, names) (i, x) => Id.run do
    let mut y := x
    let mut k := 0
    while taken.contains y do
      y := s!"{x}_{k}"
      k := k + 1
    return (taken.insert y, names.insert i y)
  let all := names.toList.map (·.1) ++ functions.flatMap fun (_, f) => (f.context ++ f.params.map fun p : Graph.Param => p.place).map (·.decl) ++
    f.body.foldl (init := []) (Codegen.eachStmt (fun xs x v => xs ++ (x.toList ++ match v with | .action a => Codegen.argsOf a ++ Codegen.targetsOf a | _ => []).map (·.decl)) fun xs _ => xs)
  let start : Codegen.M Func := do
    if let some t := tools then
      let cache ← Codegen.freshLike "$"
      modify ({ · with cache := some (t, cache) })
    Codegen.body f shape
  let (g, s) ← (start.run (.ofList functions)).run { names, taken, free := all.foldl max 0 + 1 }
  -- React counts who asks for a cache, so the function asks before anything else can happen.
  let g := match s.cache with
    | some (t, cache) => let (ds, ss) := g.body.span (· matches .directive _); { g with body := ds ++ t.ask cache s.slots :: ss }
    | none => g
  let g := { ← Codegen.settle s.late g with name }
  if !isShort then return g
  let originals : HashMap String String := .ofList (given.filterMap fun (i, x) => (names[i]?).map fun y => (y, ((variables[x]?).map (·.original)).getD x))
  return Tidy.run originals s.like g

end ReactCompiler.Code
