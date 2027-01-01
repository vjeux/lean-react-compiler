import Tests.Runs

/-!
# Random functions

What `lower` and `codegen` make of a function is checked by running it. Scripts that somebody writes by hand have what he thinks of, so this writes functions by chance, with much of what can go
wrong in them: names that are declared again in a block within, names that are declared outside, patterns that write captured and global variables, keys and operands that can be seen when they
are used, methods, closures, and functions that are used before their declaration.

A number says which functions come out, so each one can be made again.
-/

namespace Tests.Random

open Facts.Syntax

/-! ## Chance -/

/-- What is known at a place in the program. -/
structure Place where
  /-- The variables that have a value here, and whether they can be written. -/
  vars : List (String × Bool) := []
  /-- The variables that are declared further down. Only a function that is called later can use them. -/
  later : List (String × Bool) := []
  inLoop : Bool := false
  labels : List String := []
  /-- How deep it is in blocks and functions. -/
  depth : Nat := 0
  /-- How many loops there are around it. -/
  loops : Nat := 0

structure State where
  seed : UInt64
  /-- For the names of labels. -/
  next : Nat := 0

abbrev Gen := ReaderT Place (StateM State)

instance {α : Type} [Inhabited α] : Inhabited (Gen α) := ⟨pure default⟩

/-- Where the program is. -/
def around : Gen Place := readThe Place

/-- A number below `n` (xorshift64*). -/
def below (n : Nat) : Gen Nat := do
  let s := (← get).seed
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  modify fun t => { t with seed := s }
  return ((s * 2685821657736338717) >>> 11).toNat % (max n 1)

def chance (percent : Nat) : Gen Bool := return (← below 100) < percent

def perhaps {α : Type} (percent : Nat) (g : Gen α) : Gen (Option α) := do if ← chance percent then return some (← g) else return none

def one {α : Type} [Inhabited α] (xs : List α) : Gen α := return xs[← below xs.length]!

/-- One of these, each as often as its number says. -/
def pick {α : Type} [Inhabited α] (xs : List (Nat × Gen α)) : Gen α := do
  let mut n ← below (xs.map (·.1)).sum
  for (w, g) in xs do
    if n < w then return ← g
    n := n - w
  return default

def many {α : Type} (least most : Nat) (g : Gen α) : Gen (List α) := do (List.range (least + (← below (most - least + 1)))).mapM fun _ => g

/-- One of these with some probability. -/
def either {α : Type} (percent : Nat) (a b : Gen α) : Gen α := do if ← chance percent then a else b

/-! ## Names -/

/-- Few, so that the same ones are declared again and again. Some are also names of things outside. -/
def names : List String := ["a", "b", "c", "x", "y", "Map", "L", "ga"]

/-- What the script declares for all functions. -/
def outside : List String := ["Map", "L", "Math", "ga", "gb", "undeclared"]

def hides (x : String) (xs : List (String × Bool)) : Bool := xs.any (·.1 == x)

/-- With these declared in a block within. -/
def declaring {α : Type} (now later : List (String × Bool)) (g : Gen α) : Gen α := withReader (fun p =>
  { p with vars := now ++ p.vars.filter fun (x, _) => !hides x now && !hides x later, later := later ++ p.later.filter fun (x, _) => !hides x now && !hides x later }) g

def deeper {α : Type} (g : Gen α) : Gen α := withReader (fun p => { p with depth := p.depth + 1 }) g

/-! ## Expressions -/

def num (n : Nat) : Expr := .num n.toFloat
def call (f : String) (args : List Expr) : Expr := .call (.name f) false (args.map .expr)

/-- A variable that has a value, or something from outside that nothing here hides. -/
def variable_ : Gen Expr := do
  let p ← around
  let free := outside.filter fun x => !hides x p.vars && !hides x p.later
  if p.vars.isEmpty || ((← chance 10) && !free.isEmpty) then
    let x ← one free
    return if x == "undeclared" then .unary .typeof (.name x) else .name (if x.isEmpty then "Math" else x)
  return .name (← one (p.vars.map (·.1)))

/-- What can be written here: a variable of these, or one of the script. -/
def writable : Gen (Option String) := do
  let p ← around
  let xs := (p.vars.filter (·.2)).map (·.1) ++ ["ga", "gb"].filter fun x => !hides x p.vars && !hides x p.later
  if xs.isEmpty then return none else return some (← one xs)

def property : Gen String := one ["a", "b", "k", "m"]

mutual

/-- `n` says how large it can get. -/
partial def expr (n : Nat) : Gen Expr := do
  let small := n / 2
  if n < 2 then
    return ← pick [(8, variable_), (3, return num (← below 4)), (1, return .text (← one ["", "s", "a"])), (1, one [.null, .bool true, .bool false, .undefined])]
  pick [
    (6, variable_),
    (4, return call "see" [← expr (n - 1)]),
    (4, return .binary (← one [.add, .sub, .mul, .lt, .same, .ne, .add]) (← expr small) (← expr small)),
    (3, return .binary (← one [.and, .or, .coalesce]) (.seq [← expr small]) (.seq [← expr small])),
    (2, return .cond (← expr small) (← expr small) (← expr small)),
    (1, return .unary (← one [.not, .typeof, .minus, .void, .plus]) (← expr (n - 1))),
    (4, return .member (← expr (n - 1)) false (← key small)),
    (2, return .chain (.member (.member (← expr small) true (.name (← property))) (← chance 30) (← key small))),
    (1, return .chain (.call (.member (← expr small) (← chance 50) (.name "m")) true [.expr (← expr small)])),
    (3, object small),
    (2, return .array (← many 0 3 do if ← chance 25 then return .spread (.array [.expr (← expr small)]) else return .expr (← expr small))),
    (1, return .template [[0x28], [0x2C], [0x29]] [← expr small, ← expr small]),
    (4, assignment small),
    (2, update small),
    (3, return .func (← func small (← chance 60))),
    (2, return .call (.func (← func small true)) false (← many 0 2 (return .expr (← expr small)))),
    (3, return .call (← callee small) false (← many 0 2 (return .expr (← expr small)))),
    (2, return .call (.member (← expr small) false (← key small)) false [.expr (← expr small)]),
    (1, return .seq [← expr small, ← expr small]),
    (1, return call "O" [num (← below 3)]),
    (1, return call "N" [num (← below 3)])]

/-- Something that is likely to be a function. -/
partial def callee (n : Nat) : Gen Expr := do
  if ← chance 60 then variable_ else return .func (← func n (← chance 50))

partial def key (n : Nat) : Gen Key := do
  pick [(4, return .name (← property)), (2, return .computed (call "K" [.text (← property)])), (1, return .computed (← expr n)), (1, return .computed (num (← below 2)))]

partial def object (n : Nat) : Gen Expr := do
  let ps ← many 0 4 do pick [
    (4, return Property.value (.name (← property)) (← expr n)),
    (1, do let x ← variable_; return match x with | .name x => .value (.name x) (.name x) | e => .value (.name "a") e),
    (2, return .value (.computed (call "K" [.text (← property)])) (.seq [num 0, ← expr n])),
    (2, return .spread (← expr n)),
    (2, return .method (← key 0) .method (← func n false))]
  return .object ps

partial def place (n : Nat) : Gen Expr := do
  match ← writable with
  | some x => if ← chance 50 then return .name x else return .member (← expr n) false (← key n)
  | none => return .member (← expr n) false (← key n)

partial def assignment (n : Nat) : Gen Expr := do
  if ← chance 15 then return .assign none (← pattern n) (← expr n)
  let op ← if ← chance 50 then pure none else some <$> one [.add, .sub, .mul, .or, .and, .coalesce]
  return .assign op (.target (← place n)) (← expr n)

partial def update (n : Nat) : Gen Expr := do
  let x ← place n
  -- `++` of a variable from outside is left alone, and would take the whole function with it.
  match x with
  | .name x => if hides x (← around).vars then return .update (← chance 50) (← chance 50) (.name x) else return num 1
  | x => return .update (← chance 50) (← chance 50) x

/-- A pattern of variables that there are. -/
partial def pattern (n : Nat) : Gen Pattern := do
  let part : Gen Pattern := do match ← writable with | some x => return .target (.name x) | none => return .target (.member (.name "Math") false (.name "zz"))
  let ps ← many 1 3 do return PatternProperty.mk (.name (← property)) (← part) (← perhaps 30 (expr n))
  return .object ps (← perhaps 20 part)

/-- A pattern of new variables. -/
partial def declared (n : Nat) (xs : List String) : Gen Pattern := do
  if ← chance 50 then
    return .object (← xs.mapM fun x => return .mk (.name (← property)) (.target (.name x)) (← perhaps 30 (expr n))) none
  return .array (← xs.mapM fun x => return .slot (.target (.name x)) (← perhaps 20 (return num 7))) none

partial def func (n : Nat) (arrow : Bool) : Gen Func := deeper do
  let params := (← many 0 3 (one names)).eraseDups
  -- A default can use all parameters, also one that isn't there yet.
  let slots ← params.mapM fun x => do
    let init ← perhaps 15 (either 50 (return num 5) (declaring (params.map (·, true)) [] (expr (n / 4))))
    return Slot.slot (← either 85 (return .target (.name x)) (return .object [.mk (.name (← property)) (.target (.name x)) none] none)) init
  let isShort ← if arrow then chance 60 else pure false
  let here ← around
  -- All that is declared further down has its value when this is called, if it's called late enough.
  let body ← withReader (fun p => { p with inLoop := false, labels := [], loops := 0 }) <| declaring (params.map (·, true)) [] <| do
    let g (g : Gen (List Stmt)) : Gen (List Stmt) := if here.later.isEmpty then g else do if ← chance 40 then withReader (fun p => { p with vars := p.vars ++ p.later, later := [] }) g else g
    g do
      if isShort then return [.return_ (some (← expr n))]
      -- The body is a block within the function, since it can't declare the names of its parameters again.
      return [.expr (call "tick" []), .block (← block (n / 2))] ++ (← perhaps 70 (return .return_ (some (← expr n)))).toList
  return { name := none, arrow, async := false, generator := false, params := slots, rest := if (← chance 10) && !params.contains "rest" then some (.target (.name "rest")) else none, body }

/-- Some statements that declare some variables. -/
partial def block (n : Nat) : Gen (List Stmt) := deeper do
  let fresh ← many 0 3 (one names)
  -- One that is declared further down is used too early now and then.
  let fresh := fresh.eraseDups
  let count ← many 1 4 (pure ())
  lines n (fresh.map (·, true)) count.length []

/-- `left` statements, and declarations of the variables in `later` among them. The ones in `now` are declared already. -/
partial def lines (n : Nat) (later : List (String × Bool)) (left : Nat) (now : List (String × Bool)) : Gen (List Stmt) := declaring now later do
  match later with
  | [] => if left == 0 then return [] else return (← stmt n) :: (← lines n [] (left - 1) now)
  | (x, _) :: rest =>
    if ← chance 45 then
      let kind ← one [DeclKind.let_, .const, .let_]
      if ← chance 25 then
        let xs := x :: (rest.take 1).map (·.1)
        let value ← pick [(2, object (n / 2)), (1, return .array [.expr (← expr (n / 2)), .expr (num 3)]), (1, return call "O" [num 1])]
        return .decl kind [.slot (← declared (n / 2) xs) (some value)] :: (← lines n (rest.drop 1) left (xs.map (·, kind != .const) ++ now))
      if ← chance 30 then return .func { (← func n false) with name := some x } :: (← lines n rest left ((x, true) :: now))
      let value ← if kind == .let_ && (← chance 20) then pure none else some <$> expr n
      return .decl kind [.slot (.target (.name x)) value] :: (← lines n rest left ((x, kind != .const) :: now))
    if left == 0 then lines n rest 0 now
    else if ← chance 3 then return .expr (call "see" [.name x]) :: (← lines n later (left - 1) now)
    else return (← stmt n) :: (← lines n later (left - 1) now)

partial def stmt (n : Nat) : Gen Stmt := do
  -- Nobody writes `x;`, and a function that reads a variable for nothing keeps it.
  let shown (e : Expr) : Stmt := .expr (if e matches .name _ then call "see" [e] else e)
  let p ← around
  let small := n / 2
  if p.depth > 7 || n < 2 then return shown (← expr n)
  pick [
    (8, return shown (← expr n)),
    -- A `var` is a variable of the whole function, so that it needs a name that nothing else has. It can be declared more than once.
    (2, return .decl .var [.slot (.target (.name (← one ["v", "w"]))) (← perhaps 70 (expr n))]),
    (1, return .expr (.assign none (.target (.name (← one ["v", "w"]))) (← expr small))),
    (3, return .if_ (← expr small) (.block (← block small)) (← perhaps 50 (return .block (← block small)))),
    (2, return .block (← block small)),
    (if p.loops < 2 then 2 else 0, do
      -- The variable of the loop isn't written in it, and no function gets it, so that the loop ends and has a graph.
      let i := s!"i{p.depth}"
      let body ← withReader (fun p => { p with inLoop := true, loops := p.loops + 1 }) (block small)
      return .for_ (some (.decl .let_ [.slot (.target (.name i)) (some (num 0))])) (some (.binary .lt (.name i) (num 3))) (some (.update (← chance 50) true (.name i)))
        (.block (.expr (call "see" [.name i]) :: body))),
    (if p.loops < 2 then 1 else 0, do
      let i := s!"w{p.depth}"
      let body ← withReader (fun p => { p with inLoop := true, loops := p.loops + 1 }) (block small)
      let test := Expr.binary .gt (.update false false (.name i)) (num 0)
      return .block [.decl .let_ [.slot (.target (.name i)) (some (num 2))], if ← chance 50 then .while_ test (.block body) else .doWhile (.block body) test]),
    (if p.loops < 2 then 1 else 0, do
      let x ← one names
      let inside := withReader (fun p => { p with inLoop := true, loops := p.loops + 1 })
      -- The variable hides another one in the object, too.
      let object ← either 50 (either 20 (declaring [(x, false)] [] (object small)) (object small)) (return call "O" [num 1])
      let kind ← one [DeclKind.const, .let_]
      match ← (if ← chance 30 then writable else pure none) with
      | some y => return .forIn (.assign (.target (.name y))) object (.block (← inside (block small)))
      | none => return .forIn (.decl kind (.target (.name x)) none) object (.block [.block (← inside (declaring [(x, kind == .let_)] [] (block small)))])),
    (2, do
      let l := s!"l{(← get).next}"
      modify fun s => { s with next := s.next + 1 }
      return .labelled l (.block (← withReader (fun p => { p with labels := l :: p.labels }) (block small)))),
    (if p.labels.isEmpty then 0 else 2, return .if_ (← expr small) (.block [.break_ (some (← one p.labels))]) none),
    (if p.inLoop then 2 else 0, return .if_ (← expr small) (.block [← one [.break_ none, .continue_ none]]) none),
    (if p.loops < 2 then 1 else 0, do
      -- Out of a loop, or on with it, from another one within.
      let l := s!"l{(← get).next}"
      modify fun s => { s with next := s.next + 1 }
      let (i, j) := (s!"i{p.depth}", s!"j{p.depth}")
      let inside := withReader (fun p => { p with inLoop := true, loops := p.loops + 2 })
      let jump ← one [Stmt.break_ (some l), .continue_ (some l)]
      let inner := Stmt.for_ (some (.decl .let_ [.slot (.target (.name j)) (some (num 0))])) (some (.binary .lt (.name j) (num 2))) (some (.update false true (.name j)))
        (.block [.expr (call "see" [.name j]), .if_ (← expr small) (.block [jump]) none, .block (← inside (block small))])
      return .labelled l (.for_ (some (.decl .let_ [.slot (.target (.name i)) (some (num 0))])) (some (.binary .lt (.name i) (num 2))) (some (.update true true (.name i)))
        (.block (.expr (call "see" [.name i]) :: inner :: (← inside (block small)))))),
    (1, return .if_ (← expr small) (.block [.return_ (some (← expr small))]) none),
    (1, return .if_ (← expr small) (.block [.expr (call "fail" [← expr small])]) none),
    (1, do
      let cases ← many 1 3 do return Case.mk (some (num (← below 4))) ([.block (← block small)] ++ (← perhaps 50 (return .break_ none)).toList)
      return .switch (← expr small) (cases ++ (← perhaps 50 (return ⟨none, [.expr (← expr small)]⟩)).toList)),
    (1, do
      let x ← one names
      return .try_ (← block small) (some ⟨some (.target (.name x)), ← declaring [(x, true)] [] (return [.block (← block small)])⟩) none)]

end

/-- A function with this number. -/
def function (seed : Nat) : Func := Id.run do
  let g : Gen Func := do
    -- Every second one is small, so that what goes wrong is easy to see.
    let size := if seed % 2 == 0 then 2 + seed / 2 % 4 else 6 + seed / 2 % 5
    let f ← withReader (fun p => { p with vars := [] }) <| declaring ([("p", true), ("q", true), ("r", false)]) [] (deeper (block size))
    return { name := some s!"f{seed}", arrow := false, async := false, generator := false, params := ["p", "q", "r"].map fun x => .slot (.target (.name x)) none, rest := none, body := f ++ [.return_ (some (.array [.expr (← expr 6), .expr (.name "v"), .expr (.name "w")])), .decl .var [.slot (.target (.name "v")) none, .slot (.target (.name "w")) none]] }
  return ((g.run {}).run { seed := (UInt64.ofNat seed + 1) * 0x9E3779B97F4A7C15 }).1

/-- What the functions use. All that they do with it can be seen: `see` says what it gets, `K` is a key that says when it becomes text, `N` the same as a number, and `O` an object that says what is
read and written. -/
def prelude_ : String := "
\"use strict\";
var ga = 1, gb = 2;
let trace = [], ticks = 0;
const show = (x, d = 2) => typeof x === 'function' ? `function ${x.name}/${x.length}` : typeof x === 'symbol' ? 'symbol' : Array.isArray(x) ? d ? '[' + x.slice(0, 6).map((y) => show(y, d - 1)).join(' ') + ']' : '[]' : typeof x === 'object' && x !== null ? d ? '{' + Reflect.ownKeys(x).slice(0, 6).map((k) => String(k) + ':' + show(Reflect.getOwnPropertyDescriptor(x, k).value, d - 1)).join(' ') + '}' : '{}' : String(x).slice(0, 40);
const note = (x) => { if (trace.length < 300) trace.push(x); };
function see(x) { note(show(x)); return x; }
function L(x) { note('L ' + show(x)); return x; }
function K(k) { return { toString() { note('key ' + k); return k; } }; }
function N(n) { return { valueOf() { note('number ' + n); return n; } }; }
function O(n) { return new Proxy(n ? { a: n, b: { a: n, m(x) { return [this === undefined, x]; } }, m(x) { note('m'); return x; }, k: null } : {}, {
  get(t, k, r) { note('get ' + String(k)); return Reflect.get(t, k, r); }, set(t, k, v, r) { note('set ' + String(k)); return Reflect.set(t, k, v, r); } }); }
function tick() { if (++ticks > 150) throw 'too many calls'; }
function fail(x) { throw x; }
function attempt(name, f) { trace = []; ticks = 0; ga = 1; gb = 2; let r; try { r = 'gives ' + show(f()); } catch (e) { r = 'throws ' + (e instanceof Error ? e.name : show(e)); } print(name + ' ' + r + ' | ' + trace.join(', ') + ' | ' + show(ga) + ' ' + show(gb)); }
"

/-- A script with these functions, each called with three lists of arguments. -/
def script (seeds : List Nat) : Except String Script := do
  let fs := seeds.map function
  let calls := seeds.flatMap fun s => ["1, 'a', {a: 1, b: 2}", "O(1), (x) => [x], [1, 2, 3]", "undefined, null, 0"].map fun args => s!"attempt('f{s}', () => f{s}({args}));\n"
  return (← read (Facts.Source.ofString prelude_)) ++ fs.map .func ++ (← read (Facts.Source.ofString (String.join calls)))

/-- What came out for a function. -/
inductive Outcome where
  | same
  /-- It has no graph. -/
  | alone (why : String)
  /-- It has a graph that is the same, and no text. -/
  | unprinted (why : String)
  /-- Nothing is claimed of a run that stops. That should be rare. -/
  | stops (why : String)
  | wrong (what : String)

/-- Runs the function with this number in all four ways. -/
def outcome (r : Ready) (seed : Nat) : Outcome := Id.run do
  let name := s!"f{seed}"
  let f := function seed
  let text (f : Func) : String := Facts.Source.toText (Facts.Syntax.print [.func f])
  let .ok s := script [seed] | return .wrong s!"  {text f}\n  can't be read"
  let source := Facts.Syntax.print s
  let .ok s := read source | return .wrong s!"  {text f}\n  can't be read again"
  let l ← match (graphs s).lookup name with
    | some (.ok l) => l
    | some (.error why) => return .alone why
    | none => return .wrong "  isn't there"
  let a ← match r.asIs source with
    | .ok a => a
    | .error why => return .stops s!"as it is: {why}"
  let difference (what : String) : Except String Result → String
    | .ok b => match (a.printed.zip b.printed).find? fun (x, y) => x != y with
      | some (x, y) => s!"  as it is: {x}\n  {what}: {y}"
      | none => s!"  as it is: {a.ended}\n  {what}: {b.ended}"
    | .error e => s!"  {what}: {e}"
  match r.withGraphs source [(name, l)] with
  | .ok b => if a != b then return .wrong s!"  {text f}\n{difference "as a graph" (.ok b)}"
  | .error why => return .stops s!"{why}\n  {text f}"
  match again name l with
  | .error why => return .unprinted s!"{why}\n  {text f}"
  | .ok g =>
    let b := r.asIs (Facts.Syntax.print (withFunctions s [(name, g)]))
    if b.toOption != some a then return .wrong s!"  {text f}\n  {text g}\n{difference "printed again" b}"
    match ((compile s).lookup name).getD (.error "it isn't there") with
    | .error why => return .unprinted s!"after the passes, {why}\n  {text f}"
    | .ok { text := g, .. } =>
      let b := r.asIs (Facts.Syntax.print (withFunctions s [(name, g)]))
      if b.toOption == some a then return .same
      return .wrong s!"  {text f}\n  {text g}\n{difference "compiled" b}"

def main (first count : Nat) : IO UInt32 := do
  let r ← IO.ofExcept ready
  let tasks := (List.range count).map fun i => (first + i, Task.spawn fun _ => outcome r (first + i))
  let mut same := 0
  let mut wrong := []
  let mut others : Std.HashMap String (Nat × String) := {}
  for (seed, t) in tasks do
    let add (what why : String) := fun (m : Std.HashMap String (Nat × String)) =>
      -- Without the name of the variable.
      let key := s!"{what}: {(((why.splitOn "\n").headD "").splitOn ": ").headD ""}"
      -- The shortest one of each kind is shown.
      let this := s!"{seed}:{"\n".intercalate ("" :: (why.splitOn "\n").tail)}"
      m.insert key (match m[key]? with | some (n, other) => (n + 1, if this.length < other.length then this else other) | none => (1, this))
    match t.get with
    | .same => same := same + 1
    | .alone why => others := add "no graph" why others
    | .unprinted why => others := add "no text" why others
    | .stops why => others := add "stops" why others
    | .wrong what => wrong := s!"{seed} is wrong:\n{what}" :: wrong
  -- The shortest ones are the easiest to understand.
  for what in (wrong.mergeSort fun a b => a.length ≤ b.length).take 6 do IO.println what
  IO.println s!"{count} functions: {same} do the same in all four ways, {wrong.length} are wrong"
  for (key, n, this) in others.toList.mergeSort fun a b => b.2.1 ≤ a.2.1 do
    IO.println s!"  {n}  {key}"
    if !key.startsWith "no graph" then IO.println s!"    {this}"
  return if wrong.isEmpty then 0 else 1

end Tests.Random
