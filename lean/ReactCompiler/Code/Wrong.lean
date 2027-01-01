import ReactCompiler.Compile

/-!
# Wrong blocks of JavaScript

The examples of what the check of the blocks refuses are in a small language (`ReactCompiler.Small.Examples`). Here are those that are about an instruction of JavaScript: what it does isn't what it
looks like.

In each of them `const x = f()` is remembered, and what comes after it uses `x`. When that can change `x`, the next render gets a changed one, and shows something else than the source.
-/

namespace ReactCompiler.Code.Wrong

open Tree

def v (id : Nat) : Place := { id }

def i (x : Nat) (o : Op) (args : List Nat := []) (targets : List Nat := []) : Graph.Instr Op := { id := x, lvalue := v x, action := .op o (args.map v) .const (targets.map v) }

/-- What comes after `const x = f()`: an instruction with `x`, which is 2, and maybe `1`, which is 3, and what it writes. -/
structure Use where
  op : Op
  args : List Nat := [2]
  targets : List Nat := []

def one : Op := .primitive (.number (.rational 1 1))

/-- `const x = f(); return x.a`, with another use in place of `x.a`. The value is the first target, if there is one. -/
def uses (f : Global) (u : Use) : Graph.Function Op Ask where
  returns := v 6
  entry := 0
  blocks := [{
    id := 0, lastId := 5, last := .return .explicit (v (u.targets.headD 4))
    instrs := [i 1 (.loadGlobal f false), i 2 (.call []) [1], i 3 one, i 4 u.op u.args u.targets] }]

def call : Action Op := .op (.call []) [v 1] .const
def Use.action (u : Use) : Action Op := .op u.op (u.args.map v) .const (u.targets.map v)

/-- What the use is for the rules of React. -/
def role (f : Global) (u : Use) : Option Rules.Role := (passes {} (fun _ => none) [(0, uses f u)]).toOption.map (·.role u.action)

def instrs (f : Global) (u : Use) : List (Instr Op Ask) :=
  let run (x : Nat) (a : Action Op) : Instr Op Ask := { lvalue := some (v x), value := .action a }
  [run 1 (.op (.loadGlobal f false) [] .const), run 2 call, run 3 (.op one [] .const), run 4 u.action]

/-- The block has the first `n` instructions. -/
def remembers (f : Global) (u : Use) (n : Nat) : Function Op Ask where
  body := .scope { id := 2 } ((instrs f u).take n |>.map .instr) :: ((instrs f u).drop n |>.map .instr) ++ [.terminal (.return (v (u.targets.headD 4))) none]

/-- Whether the check accepts the function with such a block, when `r` is what the use is. -/
def accepts (f : Global) (u : Use) (r : Option Rules.Role) (n : Nat := 2) : Bool :=
  let role (a : Action Op) : Rules.Role := if a = u.action then r.getD .calls else if a = call then .calls else match a with
    | .op (.loadGlobal ..) .. => .reads
    | _ => .computes
  let (f, G) := Blocks.complete role (remembers f u n)
  Blocks.check role G f

/-- The use is a call, and the check refuses a block that ends before it. It would accept the block when the use did what it looks like. With the use in the block there is nothing wrong. -/
def isRefused (f : Global) (u : Use) (looksLike : Rules.Role) : Bool :=
  role f u = some .calls && !accepts f u (role f u) && accepts f u (some looksLike) && accepts f u (role f u) 4

/-- A function of the module, of which nothing is known. -/
def some' : Global := .moduleLocal "f"

/-- `const [a] = x`, where `function* f() { yield 1 }`: a generator is its own iterator, and nothing is left in it after the pattern. When only the call is remembered, the second render gets
`undefined`. -/
def first : Use := { op := .destructure (.array [.one]), targets := [5] }
/-- `[...x]` -/
def spread : Use := { op := .array [.spread] }
/-- `x.a`, where `f` is `() => ({ n: 0, get a() { return this.n++; } })`. -/
def load : Use := { op := .propertyLoad (.name "a") }
/-- `const { a } = x` -/
def pick : Use := { op := .destructure (.object [.name "a"] false), targets := [5] }
/-- `({ ...x })` -/
def copy : Use := { op := .object [.spread] }
/-- `x + 1`, where `f` is `() => ({ n: 0, valueOf() { return this.n++; } })`. -/
def plus : Use := { op := .binary .add, args := [2, 3] }
/-- `-x` -/
def minus : Use := { op := .unary .minus }

#guard isRefused some' first .reads
#guard isRefused some' spread .makes
#guard isRefused some' load .reads
#guard isRefused some' pick .reads
#guard isRefused some' copy .makes
#guard isRefused some' plus .computes
#guard isRefused some' minus .computes

/-- `typeof x` runs nothing, whatever `x` is, and neither does `x === 1`. -/
def kind : Use := { op := .unary .typeof }
def same : Use := { op := .binary .same, args := [2, 3] }

#guard role some' kind = some .computes
#guard accepts some' kind (role some' kind)
#guard role some' same = some .computes

/-- Nobody may change what a hook has given, and with `useState` it's an array. So it makes no difference what runs. -/
def useState : Global := .importSpecifier "useState" "react" "useState"

#guard role useState first = some .reads
#guard role (.global "useNames") first = some .reads
#guard role (.global "useNames") load = some .reads
#guard role (.global "useNames") plus = some .computes

/-- `let x = f(); x++`: what is in the variable afterwards is a number, and what was in it before can be an object. -/
def update : Graph.Function Op Ask where
  returns := v 6
  entry := 0
  blocks := [{
    id := 0, lastId := 5, last := .return .explicit (v 3)
    instrs := [i 1 (.loadGlobal some' false), i 2 (.call []) [1], { id := 3, lvalue := v 3, action := .store .let (v 7) (v 2) },
      { id := 4, lvalue := v 4, action := .op (.update false true) [v 7] .reassign [v 7] }] }]

#guard (passes {} (fun _ => none) [(0, update)]).toOption.map (·.role (.op (.update false true) [v 7] .reassign [v 7])) = some .calls

/-- `const o = { __proto__: x }; o.a` looks at `x`, too. -/
def under : Graph.Function Op Ask where
  returns := v 6
  entry := 0
  blocks := [{
    id := 0, lastId := 5, last := .return .explicit (v 4)
    instrs := [i 1 (.loadGlobal some' false), i 2 (.call []) [1], i 3 (.object [.named (.name "__proto__")]) [2], i 4 (.propertyLoad (.name "a")) [3]] }]

#guard (passes {} (fun _ => none) [(0, under)]).toOption.map (·.role (.op (.propertyLoad (.name "a")) [v 3] .const)) = some .calls

/-- `({ m() {} })`: a method gets its object when the literal makes it. The function was there before. -/
def method : Use := { op := .object [.method (.name "m")] }

#guard role some' method = some .calls

end ReactCompiler.Code.Wrong
