import Facts.Syntax.Print
import ReactCompiler.Flow.Live
import ReactCompiler.Flow.Order
import ReactCompiler.Code.Memo
import ReactCompiler.Code.Scopes
import ReactCompiler.Code.Instruction

/-!
# From the source to the graph

`lower` is React Compiler's `BuildHIR.ts`, for the typed syntax tree of lean-web-facts. It makes the same blocks in the same order, so that the passes after it see what they see there.

Where the instructions of React Compiler come in another order than the source runs them, these here keep the order of the source: the object of `a.b = c` is evaluated before `c`, the
properties of `{ ...a, b: f() }` are copied before `f` is called, and a nested pattern is taken apart before the next one is read (spec 002 has all of these). What can't be written as a graph,
or isn't known, stops with its name.

Nothing here has to be trusted: the graph is checked against the source (spec 002 FR3).
-/

namespace ReactCompiler.Code

open Facts (Source)
open Facts.Syntax
open Graph
open Ecma (Utf16)
open Ecma.Notation (NumberLit)
open Std (HashMap HashSet)

/-- What came out for one function of the source, and the functions within it. -/
structure Lowered where
  main : Fn
  functions : List (Fn × Function Op Ask)
  /-- The names of the variables of the source, by their numbers. All others are temporary. -/
  names : List (Nat × String)
  variables : Variables
  /-- What one sees of the function of the source. -/
  shape : FunctionShape

namespace Lower

/-- Where `break` and `continue` go. -/
structure Target where
  label : Option String
  breaks : Nat
  /-- Only a loop has one. -/
  continues : Option Nat := none
  /-- Whether a `break` without a label goes here. -/
  isPlain : Bool := true

structure State where
  nextBlock : Nat := 0
  nextId : Nat := 1
  nextFn : Nat := 0
  functions : List (Fn × Function Op Ask) := []
  variables : Variables
  ids : HashMap String Nat := {}
  /-- The variables that are made with `declareContext`. -/
  shared : HashSet String := {}
  /-- Of these, the ones that are made before their declaration. -/
  hoisted : HashSet String := {}
  /-- The functions that are made before their declaration. -/
  made : HashSet String := {}
  /-- What is declared further down in the same block. -/
  later : HashSet String := {}
  /-- How many functions there are around this place. -/
  depth : Nat := 0
  strict : Bool
  /-- The block that is being made. -/
  id : Nat := 0
  kind : BlockKind := .block
  instrs : Array (Instr Op) := #[]
  done : List (Block Op Ask) := []
  targets : List Target := []
  handlers : List Graph.Handler := []
  /-- The constants that are text, since a template is their value. -/
  texts : HashSet String := {}
  /-- The variable with the cache, when the function remembers something, and the places that its blocks have, from the first one up to the second one. -/
  cache : Option (Memo.Tools × String) := none
  slots : List (Nat × Nat) := [(0, 1)]

/-- What a name stands for that is declared outside of the function. -/
abbrev Outside := String → Global

abbrev M := ReaderT Outside (StateT State (Except String))

def unsupported {α : Type} (what : String) : M α := throw what

/-! ## Blocks -/

structure Pending where
  id : Nat
  kind : BlockKind

def reserve (kind : BlockKind) : M Pending := modifyGet fun s => (⟨s.nextBlock, kind⟩, { s with nextBlock := s.nextBlock + 1 })

/-- Ends the block that is being made, and goes on with another one. -/
def continueWith (last : Terminal Ask) (next : Pending) : M Unit := modify fun s =>
  { s with done := { id := s.id, kind := s.kind, instrs := s.instrs.toList, last } :: s.done, id := next.id, kind := next.kind, instrs := #[] }

/-- Makes a block that was reserved, and comes back to the one that was being made. -/
def enterReserved (p : Pending) (m : M (Terminal Ask)) : M Unit := do
  let before ← get
  modify fun s => { s with id := p.id, kind := p.kind, instrs := #[] }
  let last ← m
  continueWith last ⟨before.id, before.kind⟩
  modify fun s => { s with instrs := before.instrs }

def enter (kind : BlockKind) (m : M (Terminal Ask)) : M Nat := do
  let p ← reserve kind
  enterReserved p m
  return p.id

/-- Ends the block. What comes after it in the source is never reached from there. -/
def finish (last : Terminal Ask) : M Unit := do continueWith last (← reserve .block)

def currentKind : M BlockKind := return (← get).kind

def within {α : Type} (t : Target) (m : M α) : M α := do
  modify fun s => { s with targets := t :: s.targets }
  let a ← m
  modify fun s => { s with targets := s.targets.tail }
  return a

def breakTarget (label : Option String) : M Nat := do
  match (← get).targets.find? fun t => if label.isNone then t.isPlain else t.label == label with
  | some t => return t.breaks
  | none => unsupported "break without a target"

def continueTarget (label : Option String) : M Nat := do
  match (← get).targets.findSome? fun t => if label.isNone || t.label == label then t.continues else none with
  | some b => return b
  | none => unsupported "continue without a target"

/-! ## Variables and instructions -/

def temporary : M Place := modifyGet fun s => ({ id := s.nextId }, { s with nextId := s.nextId + 1 })

/-- The place of a variable of the source. -/
def placeOf (x : String) : M Place := do
  let s ← get
  match s.ids[x]? with
  | some id => return { id }
  | none => set { s with nextId := s.nextId + 1, ids := s.ids.insert x s.nextId }; return { id := s.nextId }

def push (lvalue : Place) (action : Action Op) : M Unit := do
  modify fun s => { s with instrs := s.instrs.push { lvalue, action } }
  if let h :: _ := (← get).handlers then
    let next ← reserve (← currentKind)
    continueWith (.maybeThrow next.id (some h)) next

/-- The value of an instruction in a variable of its own. -/
def give (action : Action Op) : M Place := do
  let t ← temporary
  push t action
  return t

def run (op : Op) (args : List Place := []) : M Place := give (.op op args)

def constant (p : Primitive) : M Place := run (.primitive p)

def isLocal (x : String) : M Bool := return (← get).variables.contains x
def isShared (x : String) : M Bool := return (← get).shared.contains x

def original (x : String) : M String := return ((← get).variables[x]?.map (·.original)).getD x

def units (us : Units) : Utf16 := .ofUnits us

/-- Units as a name, if they are one: no half of a surrogate pair. -/
def nameOfUnits (us : Units) : Option String :=
  let s := Source.toText us
  if Source.ofString s == us then some s else none

/-- The value of a number that is written out. -/
def number (x : Float) : NumberLit :=
  let bits := x.toBits.toNat
  let negative := bits / 2 ^ 63 == 1
  let exponent : Nat := bits / 2 ^ 52 % 2048
  let rest : Nat := bits % 2 ^ 52
  let sign (n : Nat) : Int := if negative then -(n : Int) else n
  if exponent == 2047 then if rest == 0 then .infinity negative else .nan
  else
    let (m, e) : Nat × Int := if exponent == 0 then (rest, -1074) else (rest + 2 ^ 52, (exponent : Int) - 1075)
    if m == 0 then if negative then .negativeZero else .rational 0 1
    else if 0 ≤ e then .rational (sign (m * 2 ^ e.toNat)) 1
    else
      let d := 2 ^ (-e).toNat
      let g := m.gcd d
      .rational (sign (m / g)) (d / g)

/-- `/pattern/flags` -/
def regExp (text : Units) : Op :=
  let slash := (text.length - 1) - (text.reverse.idxOf 0x2F)
  .regExp (units ((text.take slash).drop 1)) (units (text.drop (slash + 1)))

/-! ## What a part of the source uses -/

/-- The names that are used or written, and whether that is within a function in there. -/
partial def usesVisit (inside : Bool) : Visit (StateM (Array (String × Bool))) where
  expr e := match e with
    | .name x => do modify (·.push (x, inside)); return e
    | .func f => .func <$> (usesVisit true).func f
    | .object ps => (usesVisit inside).objectWith (usesVisit true).func ps
    | e => (usesVisit inside).inExpr e
  stmt s := match s with
    | .func f => .func <$> (usesVisit true).func f
    | s => (usesVisit inside).inStmt s
  stmts ss := ss.mapM (usesVisit inside).stmt
  target e := match e with
    | .name x => do modify (·.push (x, inside)); return e
    | e => (usesVisit inside).inExpr e

def usesOfStmt (s : Stmt) : List (String × Bool) := (((usesVisit false).stmt s).run #[]).2.toList
def usesOfFunc (f : Func) : List String := ((((usesVisit true).func f).run #[]).2.toList.map (·.1)).eraseDups

/-- The variables that a function captures: those of functions around it. -/
def capturedBy (f : Func) : M (List String) := do
  let s ← get
  (usesOfFunc f).filterM fun x => match s.variables[x]? with
    | some v => if v.declared == .own && s.depth < v.depth then unsupported s!"a function expression that uses its own name: {x}" else return decide (v.depth ≤ s.depth)
    | none => return false

/-- Whether nobody can tell when an expression is evaluated: it changes nothing, and it gives the same at any other time. -/
partial def isQuiet : Expr → M Bool
  | .name x => do
    if ← isLocal x then return !(← isShared x) else return x == "undefined"
  | .null | .bool _ | .num _ | .str _ | .regex _ | .func _ | .template _ [] => return true
  | .unary .minus (.num _) | .unary .plus (.num _) => return true
  | .unary .void e | .unary .not e | .unary .typeof e => isQuiet e
  | .binary .and a b | .binary .or a b | .binary .coalesce a b | .binary .same a b | .binary .notSame a b => return (← isQuiet a) && (← isQuiet b)
  | .cond a b c => return (← isQuiet a) && (← isQuiet b) && (← isQuiet c)
  | .array is => is.allM fun | .hole => return true | .expr e => isQuiet e | .spread _ => return false
  | .object ps => ps.allM fun
    | .value (.computed (.str _)) e | .value (.name _) e => isQuiet e
    | .method (.name _) .method _ => return true
    | _ => return false
  | _ => return false

/-- Whether an expression has a String for its value, whatever its parts are. -/
def isText : Expr → M Bool
  | .str _ | .template .. => return true
  | .name x => return (← get).texts.contains x
  | _ => return false

def binaryOperator : BinaryOp → Option BinaryOperator
  | .exp => some .power | .mul => some .multiply | .div => some .divide | .rem => some .remainder | .add => some .add | .sub => some .subtract
  | .shl => some .leftShift | .sar => some .rightShift | .shr => some .rightShiftZero | .lt => some .less | .gt => some .greater | .le => some .lessEqual | .ge => some .greaterEqual
  | .instanceOf => some .instanceof | .isIn => some .in | .eq => some .equal | .ne => some .notEqual | .same => some .same | .notSame => some .notSame
  | .bitAnd => some .and | .bitXor => some .xor | .bitOr => some .or | .and | .or | .coalesce => none

/-- Whether a part of a chain has a `?.` in it, which can end the chain. -/
def isOptional : Expr → Bool
  | .member e opt _ => opt || isOptional e
  | .call f opt _ => opt || isOptional f
  | _ => false

/-- Whether an expression is a function or a class without a name, which takes the name of what it is assigned to. -/
def isAnonymous : Expr → Bool
  | .func f => f.name.isNone
  | .class_ c => c.name.isNone
  | _ => false

/-- The key of a member. -/
inductive MemberKey where
  | known (p : ReactCompiler.Property)
  | computed (key : Place)

/-- An object literal on its way: the members that are evaluated and not yet there, and the object as far as it is made. -/
structure Partial where
  members : List Member := []
  values : List Place := []
  object : Option Place := none
  /-- Whether a spread is among the members: what comes after it has to wait until it's copied. -/
  copies : Bool := false

/-- What is in the object so far. -/
def Partial.flush (p : Partial) : M Partial := do
  match p.object, p.members with
  | some _, [] => return p
  | some o, ms => return { object := some (← run (.extend ms) (o :: p.values)) }
  | none, ms => return { object := some (← run (.object ms) p.values) }

def shapeOf (f : Func) (name : Utf16) (form : FunctionForm) (strict : Bool) : FunctionShape :=
  let isPlain : Slot → Bool | .slot _ none | .hole => true | _ => false
  { form, name, length := (f.params.takeWhile isPlain).length, params := f.params.length, rest := f.rest.isSome, strict }

/-- Each variable with a declaration of its own. -/
def oneByOne (ss : List Stmt) : List Stmt := ss.flatMap fun | .decl kind ds => ds.map fun d => .decl kind [d] | s => [s]

def hasUseStrict (ss : List Stmt) : Bool := ss.any fun
  | .directive t => t == Source.ofString "'use strict'" || t == Source.ofString "\"use strict\"" || t == Source.ofString "use strict"
  | _ => false

def Partial.add (p : Partial) (m : Member) (vs : List Place) : Partial := { p with members := p.members ++ [m], values := p.values ++ vs, copies := p.copies || m == .spread }

mutual

/-- The value of an expression. `name` is for a function without a name, where it gets one. -/
partial def expr (e : Expr) (name : String := "") : M Place := do
  match e with
  | .name x =>
    if ← isLocal x then
      if (← isShared x) then run .loadContext [← placeOf x] else give (.load (← placeOf x))
    else if x == "arguments" then unsupported "arguments"
    else run (.loadGlobal ((← read) x))
  | .null => constant .null
  | .bool b => constant (.boolean b)
  | .num x => constant (.number (number x))
  | .str s => constant (.string (units s))
  | .regex text => run (regExp text)
  | .template texts es =>
    let mut vs := []
    for h : i in [0:es.length] do
      let v ← expr es[i]
      -- The value becomes text before the next one is evaluated.
      let isLast ← (es.drop (i + 1)).allM isQuiet
      let v ← if isLast || (← isText es[i]) then pure v else run .toText [v]
      vs := vs ++ [v]
    match texts, vs with
    -- `${a}` alone is the text of `a`.
    | [[], []], [v] => run .toText [v]
    | _, _ => run (.template (texts.map fun t => ⟨units t, some (units t)⟩)) vs
  | .array is => do
    let (items, vs) ← items is
    run (.array items) vs
  | .object ps =>
    let p ← members {} ps
    match p.object with
    | none => run (.object p.members) p.values
    | some o => if p.members.isEmpty then return o else run (.extend p.members) (o :: p.values)
  | .func f => function f (.ofString (f.name.getD name)) (if f.arrow then .arrow else .expression)
  | .unary .delete (.member e false k) =>
    let o ← expr e
    match ← key k with
    | .known p => run (.propertyDelete p) [o]
    | .computed k => run .computedDelete [o, k]
  | .unary .typeof (.name x) =>
    let v ← if (← isLocal x) || x == "arguments" then expr (.name x) else run (.loadGlobal ((← read) x) true)
    run (.unary .typeof) [v]
  -- `-5` is a constant. So nobody takes one that isn't used for something that runs.
  | .unary .minus (.num x) => constant (.number (number (-x)))
  | .unary op e =>
    let v ← expr e
    match op with
    | .delete => unsupported "delete of something that is no property"
    | .void => run (.unary .void) [v]
    | .typeof => run (.unary .typeof) [v]
    | .plus => run (.unary .plus) [v]
    | .minus => run (.unary .minus) [v]
    | .bitNot => run (.unary .complement) [v]
    | .not => run (.unary .not) [v]
  | .update prefixed up e => update prefixed up e
  | .binary op a b => match binaryOperator op with
    | some o =>
      let v ← expr a
      let w ← expr b
      run (.binary o) [v, w]
    | none => match op with
      | .and => logical .falsehood (expr a) (expr b)
      | .or => logical .truth (expr a) (expr b)
      | _ => logical .present (expr a) (expr b)
  | .assign op t e => assignment op t e
  | .cond c a b =>
    conditional .truth (expr c) (expr a) (expr b)
  | .seq [e] => expr e
  | .seq es => do
    let next ← reserve (← currentKind)
    let result ← temporary
    let block ← enter .sequence do
      let mut last := result
      for e in es do last ← expr e
      discard <| give (.store .const result last)
      return .goto .break next.id
    continueWith (.sequence block next.id) next
    return result
  | .member (.object [.value (.name x) (.func f)]) false (.computed (.str y)) =>
    -- `{ x: () => … }["x"]` is how `codegen` gives a function a name.
    if f.name.isNone && x != "__proto__" && Source.ofString x == y then function f (.ofString x) (if f.arrow then .arrow else .expression)
    else load (← expr (.object [.value (.name x) (.func f)])) (← key (.computed (.str y)))
  | .member e false k =>
    let o ← expr e
    load o (← key k)
  | .call f false args => call f args
  | .new f args =>
    let c ← expr f
    let (items, vs) ← items args
    run (.new items) (c :: vs)
  | .chain e => chained e none
  | .tagged .. => unsupported "a tagged template"
  | .this => unsupported "this"
  | .big _ => unsupported "a BigInt literal"
  | .class_ _ => unsupported "a class"
  | .hasPrivate .. => unsupported "a private name"
  | .yield _ | .yieldAll _ => unsupported "yield"
  | .await _ => unsupported "await"
  | .newTarget => unsupported "new.target"
  | .importMeta => unsupported "import.meta"
  | .super => unsupported "super"
  | .import => unsupported "import()"
  | .member _ true _ | .call _ true _ => unsupported "a chain that is none"

/-- The key of `a.k` or `a[k]`. -/
partial def key (k : Key) : M MemberKey := do
  match k with
  | .name x => return .known (.name x)
  | .computed (.num x) => match number x with
    | .rational (.ofNat n) 1 => if n < 2 ^ 32 - 1 then return .known (.index n) else return .computed (← expr (.num x))
    | _ => return .computed (← expr (.num x))
  | .computed e => return .computed (← expr e)
  | .hidden _ => unsupported "a private name"

partial def load (o : Place) : MemberKey → M Place
  | .known p => run (.propertyLoad p) [o]
  | .computed k => run .computedLoad [o, k]

partial def store (o : Place) (k : MemberKey) (v : Place) : M Place := match k with
  | .known p => run (.propertyStore p) [o, v]
  | .computed k => run .computedStore [o, k, v]

/-- The elements of an array, or arguments. -/
partial def items (is : List Facts.Syntax.Item) : M (List Code.Item × List Place) := do
  let mut kinds := []
  let mut vs := []
  let mut copies := false
  for i in is do
    match i with
    | .hole => kinds := kinds ++ [.hole]
    | .expr e =>
      if copies && !(← isQuiet e) then unsupported "something after a spread that is evaluated later"
      kinds := kinds ++ [.one]
      vs := vs ++ [← expr e]
    | .spread e =>
      if copies && !(← isQuiet e) then unsupported "something after a spread that is evaluated later"
      kinds := kinds ++ [.spread]
      vs := vs ++ [← expr e]
      copies := true
  return (kinds, vs)

/-- The members of an object literal. -/
partial def members (p : Partial) (ps : List Facts.Syntax.Property) : M Partial := do
  let mut p := p
  for q in ps do
    let quiet ← match q with
      | .value k e => pure ((← isQuietKey k) && (← isQuiet e))
      | .method k _ _ => isQuietKey k
      | .spread e => isQuiet e
    if p.copies && !quiet then p ← p.flush
    match q with
    | .spread e => p := p.add .spread [← expr e]
    | .value k e => match ← memberKey k with
      | .inl (x, isNamed) => p := p.add (if isNamed then .named (.name x) else .plain (.name x)) [← expr e x]
      | .inr k =>
        if isAnonymous e then unsupported "a function with a computed name"
        p := p.add .computed [k, ← expr e]
    | .method k .method f => match ← memberKey k with
      | .inl (x, _) => p := p.add (.method (.name x)) [← function f (.ofString "") .method]
      | .inr k => p := p.add .computedMethod [k, ← function f (.ofString "") .method]
    | .method _ _ _ => unsupported "a getter or a setter"
  return p
where
  /-- A key that isn't a literal becomes text, which can do anything. -/
  isQuietKey : Key → M Bool
    | .computed (.str _) | .computed (.num _) => return true
    | .computed _ => return false
    | _ => return true
  /-- The name, and whether it is written as one; or the key. -/
  memberKey : Key → M ((String × Bool) ⊕ Place)
    | .name x => return .inl (x, true)
    | .computed (.str s) => match nameOfUnits s with
      | some x => return .inl (x, x != "__proto__")
      | none => return .inr (← run .toKey [← expr (.str s)])
    | .computed e => return .inr (← run .toKey [← expr e])
    | .hidden _ => unsupported "a private name"

/-- `a && b`, `a || b` and `a ?? b`: the value of `a` when the answer for it is yes. -/
partial def logical (ask : Ask) (a b : M Place) : M Place := do
  let next ← reserve (← currentKind)
  let test ← reserve .value
  let result ← temporary
  let left ← temporary
  let yes ← enter .value do
    discard <| give (.store .const result left)
    return .goto .break next.id
  let no ← enter .value do
    let right ← b
    discard <| give (.store .const result right)
    return .goto .break next.id
  continueWith (.logical test.id next.id) test
  let v ← a
  push left (.load v)
  continueWith (.branch ask left yes no next.id) next
  return result

partial def conditional (ask : Ask) (c a b : M Place) : M Place := do
  let next ← reserve (← currentKind)
  let test ← reserve .value
  let result ← temporary
  let value (m : M Place) := enter .value do
    discard <| give (.store .const result (← m))
    return .goto .break next.id
  let yes ← value a
  let no ← value b
  continueWith (.ternary test.id next.id) test
  let v ← c
  continueWith (.branch ask v yes no next.id) next
  return result

/-- The function and the object that it is called on, if there is one. -/
partial def callee (f : Expr) : M (Option Place × Place) := do
  match f with
  | .member e false k =>
    let o ← expr e
    return (some o, ← load o (← key k))
  | f => return (none, ← expr f)

partial def called (c : Option Place × Place) (args : List Facts.Syntax.Item) : M Place := do
  let (items, vs) ← items args
  match c with
  | (some o, f) => run (.methodCall items) (o :: f :: vs)
  | (none, f) => run (.call items) (f :: vs)

partial def call (f : Expr) (args : List Facts.Syntax.Item) : M Place := do
  let runtime := ["react/jsx-runtime", "react/jsx-dev-runtime"]
  let outside ← read
  let imported (x : String) (names : List String) : M (Option Global) := do
    if ← isLocal x then return none
    match outside x with
    | .importSpecifier l m i => return if runtime.contains m && names.contains i then some (.importSpecifier l m i) else none
    | _ => return none
  match f, args with
  | .name "eval", _ => if ← isLocal "eval" then called (← callee f) args else unsupported "a call of eval, which can see the variables here"
  | .name x, .expr tag :: .expr (.object ps) :: more =>
    if let some via ← imported x ["jsx", "jsxs", "jsxDEV"] then
      let fragment ← match tag with | .name y => imported y ["Fragment"] | _ => pure none
      let (kind, vs) ← match tag with
        | .str s => match nameOfUnits s with
          | some name => pure (Tag.builtin name, [])
          | none => pure (Tag.value, [← expr tag])
        | _ => if fragment.isSome then pure (Tag.value, []) else pure (Tag.value, [← expr tag])
      let p ← members {} ps
      let more ← more.mapM fun | .expr e => return e | _ => unsupported "jsx with a spread argument"
      let p ← if p.object.isSome || (p.copies && !(← more.allM isQuiet)) then p.flush else pure p
      let more ← more.mapM (expr ·)
      match p.object, fragment with
      | some _, some _ => unsupported "a fragment with a spread"
      | some o, none => run (.jsx via kind none more.length) (vs ++ [o] ++ more)
      | none, some g => run (.jsxFragment via g p.members more.length) (p.values ++ more)
      | none, none => run (.jsx via kind (some p.members) more.length) (vs ++ p.values ++ more)
    else called (← callee f) args
  | _, _ => called (← callee f) args

/-- A part of `a?.b.c`. `no` is the block where the chain ends when there is nothing. -/
partial def chained (e : Expr) (no : Option Nat) : M Place := do
  match e with
  | .member o opt k =>
    if !isOptional e then return ← expr e
    let (_, v) ← optional opt no (optionalObject o) fun (_, v) => do load v (← key k)
    return v
  | .call f opt args =>
    if !isOptional e then return ← expr e
    let (_, v) ← optional opt no (optionalCallee f) fun c => called c args
    return v
  | e => expr e
where
  optionalObject (o : Expr) (no : Nat) : M (Option Place × Place) := return (none, ← chained o (some no))
  /-- For `a?.b()` the object is needed, too. -/
  optionalCallee (f : Expr) (no : Nat) : M (Option Place × Place) := do
    if isOptional f then
      if let .member o opt k := f then
        let ((_, o), v) ← optional opt (some no) (optionalObject o) fun (_, v) => do load v (← key k)
        return (some o, v)
      return (none, ← chained f (some no))
    callee f

/-- What is before the question mark, and what is done with it. Gives both values. -/
partial def optional (opt : Bool) (no : Option Nat) (before : Nat → M (Option Place × Place)) (rest : Option Place × Place → M Place) : M ((Option Place × Place) × Place) := do
  let result ← temporary
  let next ← reserve (← currentKind)
  let yes ← reserve .value
  let no ← match no with
    | some no => pure no
    | none => enter .value do
      discard <| give (.store .const result (← constant .undefined))
      return .goto .break next.id
  let p ← reserve .value
  let before' ← get
  modify fun s => { s with id := p.id, kind := p.kind, instrs := #[] }
  let c ← before no
  -- Without a question mark it goes on in any case. The chain ends only where there is one.
  continueWith (.branch (if opt then .present else .always) c.2 yes.id no next.id) ⟨before'.id, before'.kind⟩
  modify fun s => { s with instrs := before'.instrs }
  enterReserved yes do
    discard <| give (.store .const result (← rest c))
    return .goto .break next.id
  continueWith (.optional opt p.id next.id) next
  return (c, result)

/-- `++e`, `e++`, `--e` and `e--`. -/
partial def update (prefixed up : Bool) (e : Expr) : M Place := do
  match e with
  | .name x =>
    if !(← isLocal x) then unsupported s!"{if up then "++" else "--"} of a variable that is declared outside"
    if ((← get).variables[x]?.map (·.declared)) == some .const then unsupported s!"a constant that is written: {x}"
    let p ← placeOf x
    if ← isShared x then run (.updateContext prefixed up) [p] else give (.op (.update prefixed up) [p] .reassign [p])
  | .member e false k =>
    let o ← expr e
    let (k, v) ← loadForUpdate o (← key k)
    let new ← temporary
    let old ← give (.op (.update prefixed up) [v] .const [new])
    discard <| store o k new
    return old
  | _ => unsupported "++ or -- of something else"

/-- The value of a property that is written after it. The key becomes one only once. -/
partial def loadForUpdate (o : Place) (k : MemberKey) : M (MemberKey × Place) := do
  match k with
  | .known p => return (k, ← load o (.known p))
  | .computed k =>
    let name ← temporary
    let v ← give (.op .loadForUpdate [o, k] .const [name])
    return (.computed name, v)

partial def assignment (op : Option BinaryOp) (t : Facts.Syntax.Pattern) (e : Expr) : M Place := do
  -- The value of an assignment is that of the instruction that writes.
  let value (old : M Place) (name : String) (write : Place → M Place) : M Place := do
    match op with
    | none => write (← expr e name)
    | some o => match binaryOperator o with
      | some o =>
        let old ← old
        write (← run (.binary o) [old, ← expr e])
      | none =>
        let ask : Ask := match o with | .and => .falsehood | .or => .truth | _ => .present
        logical ask old do write (← expr e name)
  match t with
  | .target (.name x) => value (expr (.name x)) (← original x) (assignName .reassign x)
  | .target (.member o false k) =>
    let o ← expr o
    let k ← key k
    if op.isNone then value (load o k) "" (store o k)
    else
      -- The old value is read once, whatever is done with it.
      let (k, old) ← loadForUpdate o k
      value (pure old) "" (store o k)
  | .target _ => unsupported "an assignment to something else"
  | p =>
    let v ← expr e
    assign .reassign p v
    return v

/-- Writes a variable. With another kind than `reassign` this is its declaration. -/
partial def assignName (kind : Kind) (x : String) (v : Place) : M Place := do
  if !(← isLocal x) then
    if kind == .reassign then run (.storeGlobal x) [v] else unsupported s!"a variable that isn't declared: {x}"
  else
    if kind == .reassign && ((← get).variables[x]?.map (·.declared)) == some .const then unsupported s!"a constant that is written: {x}"
    let p ← placeOf x
    if ← isShared x then
      unless kind == .reassign || (← get).hoisted.contains x do push p (.op (.declareContext true) [] (← hoistedKind x))
      give (.op (.storeContext (kind != .reassign)) [p, v] kind)
    else give (.store kind p v)

partial def hoistedKind (x : String) : M Kind := do
  let some v := (← get).variables[x]? | return .hoistedLet
  match v.declared with
  | .function => return .hoistedFunction
  | .const => return .hoistedConst
  | _ => return .hoistedLet

/-- Takes a value apart, or writes it. -/
partial def assign (kind : Kind) (p : Facts.Syntax.Pattern) (v : Place) : M Unit := do
  match p with
  | .target (.name x) => discard <| assignName kind x v
  | .target (.member o false k) =>
    let o ← expr o
    discard <| store o (← key k) v
  | .target _ => unsupported "a pattern that writes something else"
  | .array ps rest =>
    -- All parts are written after the last one is there. So nobody must be able to see one before.
    let later (i : Nat) := Scopes.boundInAll (ps.drop (i + 1)) ++ rest.elim [] Scopes.boundIn
    unless (← ps.zipIdx.allM fun (p, i) => match p with | .hole => return true | .slot p init => canWait p init (later i)) && (← rest.toList.allM (canWait · none [])) do
      unsupported "an array pattern with a part that somebody can see before the next one is there"
    let mut items : List Code.Item := []
    let mut targets := []
    let mut after := []
    for p in ps do
      match p with
      | .hole => items := items ++ [.hole]
      | .slot p init =>
        items := items ++ [.one]
        let (t, more) ← part kind p init
        targets := targets ++ [t]
        after := after ++ more.toList
    if let some p := rest then
      items := items ++ [.spread]
      let (t, more) ← part kind p none
      targets := targets ++ [t]
      after := after ++ more.toList
    discard <| give (.op (.destructure (.array items)) [v] kind targets)
    after.forM id
  | .object ps rest =>
    let mut names := []
    let mut targets := []
    let mut after := []
    let mut read := []
    -- What has to be done before the next property is read ends a group.
    for q in ps, i in [0:ps.length] do
      let .mk k p init := q
      match k with
      | .computed (.str _) | .name _ =>
        let x ← match k with
          | .computed (.str s) => match nameOfUnits s with | some x => pure x | none => unsupported "a pattern with an odd name"
          | .name x => pure x
          | _ => unsupported "a pattern with a computed name"
        let (t, more) ← part kind p init
        names := names ++ [ReactCompiler.Property.name x]
        targets := targets ++ [t]
        after := after ++ more.toList
        let later := (ps.drop (i + 1)).flatMap (fun | .mk _ p _ => Scopes.boundIn p) ++ rest.elim [] Scopes.boundIn
        if !(← canWait p init later) && (i + 1 < ps.length || rest.isSome) then
          if rest.isSome then unsupported "an object pattern with a rest and a part that somebody can see before the next one is there"
          discard <| give (.op (.destructure (.object names false)) [v] kind targets)
          after.forM id
          read := read ++ names
          names := []; targets := []; after := []
      | _ => unsupported "a pattern with a computed name"
    if let some p := rest then
      let (t, more) ← part kind p none
      targets := targets ++ [t]
      after := after ++ more.toList
    if !names.isEmpty || rest.isSome || read.isEmpty then
      discard <| give (.op (.destructure (.object names rest.isSome)) [v] kind targets)
    after.forM id

/-- Whether nobody can tell when a part of a pattern is written: it goes into a variable that only this function has, and the parts after it don't write that one or one that `init` needs. -/
partial def canWait (p : Facts.Syntax.Pattern) (init : Option Expr) (later : List String) : M Bool := do
  match p, init with
  | .target (.name x), none => return (← isLocal x) && !(← isShared x)
  | .target (.name x), some e =>
    let uses := ((((usesVisit false).expr e).run #[]).2.toList.filter (!·.2)).map (·.1)
    return (← isLocal x) && !(← isShared x) && (← isQuiet e) && !(x :: uses).any later.contains
  | _, _ => return false

/-- The variable for a part of a pattern, and what is left to do with it. -/
partial def part (kind : Kind) (p : Facts.Syntax.Pattern) (init : Option Expr) : M (Place × Option (M Unit)) := do
  -- `= void 0` changes nothing but the `length` of the function.
  match p, init.filter fun | .unary .void (.num _) => false | _ => true with
  | .target (.name x), none =>
    if (← isLocal x) && !(← isShared x) then
      if kind == .reassign && ((← get).variables[x]?.map (·.declared)) == some .const then unsupported s!"a constant that is written: {x}"
      return (← placeOf x, none)
    else let t ← temporary; return (t, some (discard <| assignName kind x t))
  | p, init =>
    let t ← temporary
    return (t, some (assignWithDefault kind p init t))

/-- With the value of `init` when there is none. -/
partial def assignWithDefault (kind : Kind) (p : Facts.Syntax.Pattern) (init : Option Expr) (v : Place) : M Unit := do
  match init with
  | none => assign kind p v
  | some e =>
    let name ← match p with | .target (.name x) => original x | _ => pure ""
    let w ← conditional .truth (do run (.binary .same) [v, ← constant .undefined]) (expr e name) (pure v)
    assign kind p w

-- Functions

/-- The instruction that makes a function. -/
partial def function (f : Func) (name : Utf16) (form : FunctionForm) : M Place := do
  if f.async then unsupported "an async function"
  if f.generator then unsupported "a generator"
  -- They are in the order in which they're declared. That of their uses can change when some go away.
  let captured := (← (← capturedBy f).mapM fun x => return (x, ← placeOf x)).mergeSort fun a b => a.2.decl ≤ b.2.decl
  let args := captured.map (·.2)
  let captured := captured.map (·.1)
  let strict := (← get).strict || hasUseStrict f.body
  let fn ← body f captured strict
  let shape := shapeOf f name form strict
  run (if form == .method then .objectMethod fn shape else .function fn shape) args

/-- The graph of a function, with its number. -/
partial def body (f : Func) (captured : List String) (strict : Bool) (memo : Option Memo.Tools := none) : M Fn := do
  let before ← get
  let fn := before.nextFn
  let entry := before.nextBlock
  set { before with nextFn := fn + 1, nextBlock := entry + 1, depth := before.depth + 1, strict, id := entry, kind := .block, instrs := #[], done := [], targets := [], handlers := [], later := {} }
  let context ← captured.mapM placeOf
  /- A parameter that is a plain variable has its value from the start here, and only after those before it in the source. So they can't use it. -/
  let slots := f.params ++ (f.rest.map (Slot.slot · none)).toList
  let usesOf (p : Slot) := (((usesVisit false).slots [p]).run #[]).2.toList
  for (p, i) in slots.zipIdx do
    for q in slots.drop (i + 1) do
      if let .slot (.target (.name x)) none := q then
        if (usesOf p).any (·.1 == x) then unsupported s!"a parameter that one before it uses: {x}"
  -- What the body declares with the name of a parameter is another variable when a parameter has an expression, and a function there can tell the two apart.
  let again := f.body.flatMap Scopes.varNames ++ (Scopes.lexical f.body).map (·.1)
  if let some (x, _) := (slots.flatMap usesOf).find? fun (x, inside) => inside && again.contains x then unsupported s!"a parameter that is declared again: {x}"
  -- A parameter that isn't a plain variable gets one of its own, and is taken apart in the order of the source.
  let mut params := []
  let mut after := []
  for p in f.params do
    match p with
    | .hole => unsupported "a parameter that is none"
    | .slot p init =>
      let (t, more) ← part .let p init
      params := params ++ [{ place := t }]
      after := after ++ more.toList
  if let some p := f.rest then
    let (t, more) ← part .let p none
    params := params ++ [{ place := t, rest := true }]
    after := after ++ more.toList
  after.forM id
  for x in (f.body.flatMap Scopes.varNames).eraseDups do
    unless (← get).variables[x]?.any (·.declared == .param) do declareVar x
  let directives := f.body.filterMap fun | .directive t => some (Source.toText t) | _ => none
  -- A function that remembers something asks for its cache before anything else happens.
  let (size, statements) ← match memo, f.body.filter fun s => !(s matches .directive _) with
    | some t, s :: ss => match t.asked? s with
      | some (cache, n) =>
        if (← isLocal t.cache) || (← isLocal t.changed) then unsupported "a variable with the name of what the cache needs"
        let isPlain : Slot → Bool := fun
          | .slot (.target (.name _)) init => (init matches none | some (.unary .void (.num _)))
          | _ => false
        unless f.params.all isPlain do unsupported "a parameter with an expression before the cache"
        modify fun s => { s with cache := some (t, cache) }
        pure (n, ss)
      | none => pure (1, f.body)
    | _, _ => pure (1, f.body)
  block statements (isBody := true)
  if memo.isSome then unless (← get).slots.all (·.2 ≤ size) do unsupported "a cache that is too small"
  let undefined ← constant .undefined
  finish (.return .void undefined)
  let returns ← temporary
  let s ← get
  let isKnown := (← get).variables
  let name := f.name.map fun x => (isKnown[x]?.map (·.original)).getD x
  let g : Function Op Ask := { name, context, params, returns, entry, blocks := s.done, async := f.async, generator := f.generator, directives }
  set { s with
    functions := (fn, g) :: s.functions, depth := before.depth, strict := before.strict, id := before.id, kind := before.kind, instrs := before.instrs, done := before.done,
    targets := before.targets, handlers := before.handlers, later := before.later }
  return fn

/-- `var x`, which is there from the start and *undefined*. -/
partial def declareVar (x : String) : M Unit := do
  let p ← placeOf x
  if ← isShared x then push p (.op (.declareContext false) [] .hoistedLet) else discard <| give (.declare .let p)

-- Statements

/-- Some statements with what they declare. `isBody` says that they are the whole body of a function. In `const x = make(), read = () => x.a` each variable has a statement of its own: when `read`
is made, `x` is there. -/
partial def block (ss : List Stmt) (isBody : Bool := false) : M Unit := do
  -- Outside of strict code the name is a variable of the whole function, too (Annex B.3.2).
  if !isBody && !(← get).strict && ss.any (fun | .func _ => true | _ => false) then unsupported "a function declaration within a block of sloppy code"
  let before := (← get).later
  let declared := (Scopes.lexical ss).map (·.1)
  modify fun s => { s with later := declared.foldl .insert s.later }
  let functions := ss.filterMap fun | .func f => f.name.map (·, f) | _ => none
  list functions (oneByOne ss)
  modify fun s => { s with later := before }

/-- The statements of a block, one after the other. Those of a region and those of a block that is remembered belong together (`Code/Memo.lean`). -/
partial def list (functions : List (String × Func)) : List Stmt → M Unit
  | [] => return ()
  | s :: ss => do
    match Memo.mark? s, (← get).cache.bind fun (t, cache) => Memo.Block.read? t cache (s :: ss) with
    | some (true, k), _ =>
      let (inside, rest) := ss.span fun s => Memo.mark? s != some (false, k)
      region (.prunedScope { id := k }) (list functions inside)
      list functions (rest.drop 1)
    | some (false, _), _ => unsupported "the end of a region without its beginning"
    | none, some (b, rest) =>
      remembered functions b
      list functions rest
    | none, none =>
      prepare functions (usesOfStmt s)
      stmt s
      modify fun t => { t with later := ((Scopes.lexical [s]).map (·.1)).foldl .erase t.later }
      list functions ss

/-- Statements that are a part of the function by themselves. -/
partial def region (last : Nat → Nat → Terminal Ask) (inside : M Unit) : M Unit := do
  let next ← reserve .block
  let first ← enter .block do inside; return .goto .break next.id
  continueWith (last first next.id) next

/-- A block that is remembered. What it gives has another name after it. -/
partial def remembered (functions : List (String × Func)) (b : Memo.Block) : M Unit := do
  unless (← get).slots.all fun (i, j) => j ≤ b.first || b.first + b.size ≤ i do unsupported "two blocks with the same place in the cache"
  modify fun s => { s with slots := (b.first, b.first + b.size) :: s.slots }
  let plain (x : String) : M Place := do
    unless ← isLocal x do unsupported s!"a block that depends on something from outside: {x}"
    if ← isShared x then unsupported s!"a block with a variable that has a place of its own: {x}"
    placeOf x
  prepare functions (usesOfStmt (.block b.body) ++ b.dependencies.map (·, false))
  let dependencies ← b.dependencies.mapM fun x => return { place := ← plain x }
  let next ← reserve .block
  let first ← enter .block do block b.body; return .goto .break next.id
  let mut declarations := []
  let mut reassignments := []
  for (x, outer) in b.gives do
    let p ← plain x
    match outer with
    | none => reassignments := reassignments ++ [p]
    | some y =>
      unless (Scopes.lexical b.body).any (·.1 == x) do unsupported s!"a block that gives a variable from outside: {x}"
      if (← get).ids.contains y then unsupported s!"a variable that a function uses before its block: {y}"
      modify fun s => { s with ids := s.ids.insert y p.id, later := s.later.erase y, texts := if s.texts.contains x then s.texts.insert y else s.texts }
      declarations := declarations ++ [(p, 0)]
  -- Regions that were given up have smaller numbers.
  continueWith (.scope { id := 1000000 + b.first, dependencies, declarations, reassignments } first next.id) next

/-- Makes what these uses need before its declaration: functions, which are there from the start of a block, and a place for each variable that a function captures. -/
partial def prepare (functions : List (String × Func)) (uses : List (String × Bool)) : M Unit := do
  for (x, inside) in uses do
    if (← get).later.contains x then
      match functions.lookup x with
      | some f => makeFunction functions x f
      | none => if inside then makePlace x

partial def makePlace (x : String) : M Unit := do
  unless (← get).hoisted.contains x do
    modify fun s => { s with shared := s.shared.insert x, hoisted := s.hoisted.insert x }
    push (← placeOf x) (.op (.declareContext true) [] (← hoistedKind x))

/-- A function declaration, with those that it needs first. -/
partial def makeFunction (functions : List (String × Func)) (x : String) (f : Func) : M Unit := do
  if (← get).made.contains x then
    -- It's being made, and another one needs it: then it needs a place.
    if (← get).later.contains x then makePlace x
  else
    modify fun s => { s with made := s.made.insert x }
    prepare functions ((usesOfFunc f).map (·, true))
    let v ← function f (.ofString (← original x)) .expression
    discard <| assignName .function x v
    modify fun s => { s with later := s.later.erase x }

partial def stmt (s : Stmt) (label : Option String := none) : M Unit := do
  match s with
  | .expr e => discard <| expr e
  | .directive _ | .empty => pure ()
  | .decl kind ds => for d in ds do match d with
    | .hole => pure ()
    | .slot p init =>
      let as : Kind := match kind with | .var => .reassign | .let_ => .let | .const => .const
      match p, init with
      | .target (.name x), none =>
        if kind != .var then
          if ← isShared x then
            if (← get).hoisted.contains x then discard <| assignName as x (← constant .undefined) else push (← placeOf x) (.op (.declareContext false) [] .hoistedLet)
          else discard <| give (.declare as (← placeOf x))
      | p, none => assign as p (← constant .undefined)
      | p, some e =>
        let name ← match p with | .target (.name x) => original x | _ => pure ""
        assign as p (← expr e name)
        if let .target (.name x) := p then
          if as == .const then if ← isText e then modify fun s => { s with texts := s.texts.insert x }
  | .func f => match f.name with
    | some x =>
      unless (← get).made.contains x do
        -- It is no part of a list of statements: `if (x) function f() {}`.
        unless (← get).later.contains x do unsupported "a function declaration that is a statement by itself"
        makeFunction [(x, f)] x f
    | none => unsupported "a function declaration without a name"
  | .block ss => block ss
  | .if_ c a b =>
    let next ← reserve .block
    let yes ← enter .block do stmt a; return .goto .break next.id
    let no ← match b with
      | some b => enter .block do stmt b; return .goto .break next.id
      | none => pure next.id
    let v ← expr c
    continueWith (.if .truth v yes no next.id) next
  | .for_ start test step body => loopFor label start test step body
  | .while_ c body =>
    let test ← reserve .loop
    let next ← reserve .block
    let loop ← enter .block do
      within { label, breaks := next.id, continues := some test.id } (stmt body)
      return .goto .continue test.id
    continueWith (.while test.id loop next.id) test
    let v ← expr c
    continueWith (.branch .truth v loop next.id test.id) next
  | .doWhile body c =>
    let test ← reserve .loop
    let next ← reserve .block
    let loop ← enter .block do
      within { label, breaks := next.id, continues := some test.id } (stmt body)
      return .goto .continue test.id
    continueWith (.doWhile loop test.id next.id) test
    let v ← expr c
    continueWith (.branch .truth v loop next.id test.id) next
  | .forOf isAwait _ _ _ => unsupported (if isAwait then "for await" else "for-of, whose iterator has to be closed when the loop is left early")
  | .forIn start e body =>
    let next ← reserve .block
    let init ← reserve .loop
    let loop ← enter .block do
      within { label, breaks := next.id, continues := some init.id } (stmt body)
      return .goto .continue init.id
    let v ← run .getProperties [← expr e]
    continueWith (.forIn init.id loop next.id) init
    let x ← temporary
    let isOne ← give (.op .nextPropertyOf [v] .const [x])
    loopVariable start x isOne loop next
  | .return_ e =>
    let v ← match e with | some e => expr e | none => constant .undefined
    finish (.return .explicit v)
  | .break_ l => finish (.goto .break (← breakTarget l))
  | .continue_ l => finish (.goto .continue (← continueTarget l))
  | .throw e =>
    let v ← expr e
    unless (← get).handlers.isEmpty do unsupported "throw within try"
    finish (.throw v)
  | .try_ body (some h) none =>
    let next ← reserve .block
    let binding ← h.param.mapM fun _ => temporary
    let handler ← enter .catch do
      if let (some p, some t) := (h.param, binding) then assign .catch p t
      block h.body
      return .goto .break next.id
    let block ← enter .block do
      modify fun s => { s with handlers := { block := handler, binding } :: s.handlers }
      block body
      modify fun s => { s with handlers := s.handlers.tail }
      return .goto .try next.id
    continueWith (.try block binding handler next.id) next
  | .try_ .. => unsupported "finally"
  | .switch e cases =>
    let v ← expr e
    let next ← reserve .block
    let before := (← get).later
    let all := cases.flatMap (·.body)
    if all.any fun | .func _ => true | _ => false then unsupported "a function declaration within a switch"
    modify fun s => { s with later := ((Scopes.lexical all).map (·.1)).foldl .insert s.later }
    let mut target := next.id
    let mut made := []
    for c in cases.reverse do
      let to := target
      let block ← enter .block do
        within { label, breaks := next.id } do
          for s in oneByOne c.body do
            prepare [] (usesOfStmt s)
            stmt s
        return .goto .break to
      let test ← c.test.mapM fun e => do
        unless ← isQuiet e do unsupported "a case that isn't a plain value"
        expr e
      made := { test, block } :: made
      target := block
    modify fun s => { s with later := before }
    let cases := if made.any (·.test.isNone) then made else made ++ [{ test := none, block := next.id }]
    continueWith (.switch .same v cases next.id) next
  | .labelled l s => match s with
    | .for_ .. | .forIn .. | .forOf .. | .while_ .. | .doWhile .. => stmt s (some l)
    | s =>
      let next ← reserve .block
      let block ← enter .block do
        within { label := some l, breaks := next.id, isPlain := false } (stmt s)
        return .goto .break next.id
      continueWith (.label block next.id) next
  | .debugger => discard <| run .debugger
  | .class_ _ => unsupported "a class"
  | .with_ .. => unsupported "with"
  | .importFrom .. | .exportAll .. | .exportNames .. | .exportDecl _ | .exportDefault _ => unsupported "import or export within a function"

partial def loopFor (label : Option String) (start : Option Stmt) (test step : Option Expr) (body : Stmt) : M Unit := do
  -- There is a new variable for each time around, and functions that capture it see theirs.
  for x in (match start with | some (.decl .let_ ds) => Scopes.boundInAll ds | _ => []) do
    if (← get).variables[x]?.any Variable.isShared then unsupported s!"a function that captures the variable of a loop: {x}"
  let test' ← reserve .loop
  let next ← reserve .block
  let init ← enter .loop do
    match start with
    | some s => stmt s
    | none => discard <| constant .undefined
    return .goto .break test'.id
  let update ← step.mapM fun e => enter .loop do
    discard <| expr e
    return .goto .break test'.id
  let again := update.getD test'.id
  let loop ← enter .block do
    within { label, breaks := next.id, continues := some again } (stmt body)
    return .goto .continue again
  continueWith (.for init test'.id update loop next.id) test'
  let v ← match test with | some e => expr e | none => constant (.boolean true)
  continueWith (.branch .truth v loop next.id next.id) next

/-- What a loop over something does with each value. -/
partial def loopVariable (start : ForStart) (x isOne : Place) (loop : Nat) (next : Pending) : M Unit := do
  -- The variable is written in the body, after the question whether there is a value.
  let s ← get
  let some b := s.done.find? (·.id == loop) | unsupported "a loop without a body"
  let rest := s.done.filter (·.id != loop)
  set { s with done := rest }
  let after ← reserve .block
  enterReserved ⟨loop, .block⟩ do
    match start with
    | .decl _ _ (some _) => unsupported "for (var x = 1 in y)"
    | .decl kind p none => assign (match kind with | .var => .reassign | .let_ => .let | .const => .const) p x
    | .assign p => assign .reassign p x
    return .goto .break after.id
  modify fun t => { t with done := { b with id := after.id } :: t.done }
  continueWith (.branch .truth isOne loop next.id next.id) next

end

end Lower

/-- A variable that can be read or written before its declaration. Both throw then, and the meaning of a graph doesn't say so. `named` says which variables are those of the source. -/
def usedEarly (named : Nat → Bool) (f : Function Op Ask) : Option Nat :=
  let given := (f.context ++ f.params.map fun p : Graph.Param => p.place).map (·.id)
  -- Whoever writes a variable that is there already needs its declaration as much as whoever reads it.
  let needed (i : Instr Op) : List (Instr Op) := match i.action with
    | .store .reassign x _ => if named x.id then [{ i with action := .load x }, i] else [i]
    | .op _ _ .reassign xs => (xs.filter (named ·.id)).map (fun x => { i with action := .load x }) ++ [i]
    | _ => [i]
  let g := { f with blocks := f.blocks.map fun (b : Graph.Block Op Ask) => { b with instrs := b.instrs.flatMap needed } }
  ((g.live.getD g.entry {}).toList.filter (!given.contains ·)).head?

/-- The graph of a function of the source and of those within it. `first` is the first number of a function that isn't used yet, and `place` the one of a variable. With `memo` the function can
have blocks that are remembered, as `codegen` writes them. -/
def lower (f : Func) (isExpr : Bool) (outside : String → Global) (strict : Bool := true) (first : Fn := 0) (place : Nat := 1) (memo : Option Memo.Tools := none) : Except String Lowered := do
  let (f, variables) := resolve f isExpr
  let shared : HashSet String := variables.fold (init := {}) fun s x v => if v.isShared then s.insert x else s
  if f.async then throw "an async function"
  if f.generator then throw "a generator"
  let strict := strict || Lower.hasUseStrict f.body
  let (main, s) ← ((Lower.body f [] strict memo).run outside).run { variables, shared, strict, nextFn := first, nextId := place }
  let functions := s.functions.reverse.map fun (n, g) => (n, g.cleanUp.markPredecessors)
  let named : HashSet Nat := .ofList (s.ids.toList.map (·.2))
  for (_, g) in functions do
    if let some x := usedEarly named.contains g then throw s!"a variable that can be used before its declaration: {((s.ids.toList.find? (·.2 == x)).map (·.1)).getD "a value"}"
  let shape := Lower.shapeOf f (.ofString (f.name.getD "")) (if f.arrow then .arrow else .expression) strict
  return { main, shape, functions, names := s.ids.toList.map fun (x, i) => (i, x), variables }

end ReactCompiler.Code
