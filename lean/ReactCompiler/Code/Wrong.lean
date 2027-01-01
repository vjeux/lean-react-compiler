import EcmaEngine.KernelProgram
import ReactCompiler.Code.Beside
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

/-- The check refuses a block that ends before the use. It would accept the block when no code could run there, as with `typeof x`. With the use in the block there is nothing wrong. -/
def isRefused (f : Global) (u : Use) : Bool := !accepts f u (role f u) && accepts f u (some .tells) && accepts f u (role f u) 4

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
/-- `x.a = 1`, where `f` is `() => ({ set a(v) { … } })`. -/
def write : Use := { op := .propertyStore (.name "a"), args := [2, 3] }

#guard [first, spread, load, pick, copy, plus, minus, write].all (isRefused some')

/-- `typeof x` runs nothing, whatever `x` is, and neither do `x === 1` and `[x]`. -/
def kind : Use := { op := .unary .typeof }
def same : Use := { op := .binary .same, args := [2, 3] }
def inside : Use := { op := .array [.one] }

#guard [kind, same].all fun u => role some' u = some .tells && accepts some' u (role some' u)
#guard role some' inside = some .makes && accepts some' inside (some .makes)

/-- `const o = {}; f(o); o.a`. The component has written `o` down, and `f` can give it a getter. So the block has to have all of it. -/
def defined (inBlock : Bool) : Function Op Ask where
  body :=
    let run (x : Nat) (a : Action Op) : Stmt Op Ask := .instr { lvalue := some (v x), value := .action a }
    let make := [run 1 (.op (.loadGlobal some' false) [] .const), run 2 (.op (.object []) [] .const), run 3 (.op (.call [.one]) [v 1, v 2] .const)]
    let load := run 4 (.op (.propertyLoad (.name "a")) [v 2] .const)
    .scope { id := 2 } (if inBlock then make ++ [load] else make) :: (if inBlock then [] else [load]) ++ [.terminal (.return (v 4)) none]

def accepted (f : Function Op Ask) : Bool :=
  let role (a : Action Op) : Rules.Role := match a with
    | .op (.object _) .. => .makes
    | .op (.call _) .. => .calls
    | _ => .reads
  let (f, G) := Blocks.complete role f
  Blocks.check role G f

#guard !accepted (defined false)
#guard accepted (defined true)

/-- `({ m() {} })`: a method gets its object when the literal makes it. The function was there before. -/
def method : Use := { op := .object [.method (.name "m")] }

#guard role some' method = some .calls

/-! ## What belongs to a function of the program alone -/

namespace Own

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- A function object whose code is `code`, with what the machine makes for a call of it: an Environment Record, and an execution context that has it. -/
def called (code : Value Js) : Ref × Ref × Js.Store :=
  let (f, σ) := Js.alloc Js.empty n%"Object" [(n%"Strict", .bool true), (n%"ECMAScriptCode", code), (n%"Environment", .enum n%"hidden")]
  let (e, σ) := Js.alloc σ n%"Function Environment Record" [(n%"FunctionObject", .obj f), (n%"OuterEnv", .enum n%"hidden")]
  let (c, σ) := Js.alloc σ n%"execution context" [(n%"Function", .obj f), (n%"Realm", .null), (n%"LexicalEnvironment", .record e)]
  (f, c, σ)

/-- One that is compiled, and one that isn't. -/
def ours := called (Called.code ⟨0, 0, false, []⟩)
def other := called .null

/-- Whether a step can look at a slot of the function, and at a component of the execution context of its call. -/
def sees (w : Ref × Ref × Js.Store) (ofFunction : Bool) (slot : Name) : Bool :=
  match (keeping w.2.2).eval ⟨es2026, [], [], 0⟩ #[if ofFunction then .obj w.1 else .record w.2.1] (.field (.var 0) slot) w.2.2 with
  | .ok _ _ => true
  | .fail _ _ => false

-- of a compiled function nobody sees the text, where it was made, or the variables of its call
#guard sees ours true n%"Strict" && sees ours false n%"Realm"
#guard !sees ours true n%"ECMAScriptCode" && !sees ours true n%"Environment" && !sees ours false n%"LexicalEnvironment"
#guard sees other true n%"ECMAScriptCode" && sees other true n%"Environment" && sees other false n%"LexicalEnvironment"

/-- A filling in which these two function objects keep their code to themselves. -/
def keptBy (w : Ref × Ref × Js.Store) : Filling Js.toSorts := { addr := id, addr_inj := .inl, unknown := fun _ => none, secret := (Nat.beq · w.1) }

-- `Setting.outside` is about the first one. In the second one a function that isn't compiled would have other code, and steps can see that.
example : Hides (keptBy ours) ours.2.2 where
  unknown _ := rfl
  marks _ := rfl
  unsaid _ _ := rfl
  shared _ := rfl
  stays _ := rfl
  both := rfl
  own r h := by cases Nat.eq_of_beq_eq_true h; rfl

example : ¬Hides (keptBy other) other.2.2 := fun h => absurd (h.own other.1 rfl) (by decide)

/-! What the activations outside settle, and what they don't. -/

def frame (a : AlgId) : Frame Js.toSorts := .alg a 0 #[] 0

-- A step with a BigInt asks whether an operator of the script waits for it. So nothing is said of a text in which one waits right below.
#guard isCalm (M := Js) [frame n%"EvaluateCall"] && !isCalm (M := Js) [frame n%"ApplyStringOrNumericBinaryOperator"] && !isCalm (M := Js) [frame n%"EvaluateCall", frame n%"ParseJSON"]
#guard !quietAbout (M := Js) es2026 [frame n%"ApplyStringOrNumericBinaryOperator"] .operator
-- A sort is settled when whoever began it is there, too, and not otherwise.
#guard settles [frame n%"SortIndexedProperties", frame n%"%TypedArray.prototype.sort%"] .sorted && !settles [frame n%"SortIndexedProperties"] .sorted
#guard isSortingTypedArray [frame n%"SortIndexedProperties", frame n%"%TypedArray.prototype.sort%"] && !isSortingTypedArray [frame n%"SortIndexedProperties"]
-- Nobody knows of an array that it isn't being joined further down.
#guard !settles [frame n%"%Array.prototype.join%"] .joined

end Own

/-! ## Calls of `useMemo` -/

namespace Memo

/-- `const x = useMemo(() => …, [a]); return x`, where `hook` is called, and `more` comes after it. -/
def memo (hook : Global) (more : List (Graph.Instr Op) := []) : Graph.Function Op Ask where
  params := [{ place := v 1 }]
  returns := v 9
  entry := 0
  blocks := [{
    id := 0, last := .return .explicit (v 6)
    instrs := [i 2 (.loadGlobal hook), i 3 (.function 1 default) [1], i 4 (.array [.one]) [1], i 6 (.call [.one, .one]) [2, 3, 4]] ++ more }]

def useMemo : Global := .importSpecifier "useMemo" "react" "useMemo"

/-- What is there when React has forgotten. -/
def forgotten (f : Graph.Function Op Ask) : List (Option (Forgotten Op)) := (f.blocks.flatMap (·.instrs)).map (Forget.what f (.ofList [6]))

-- the function is called, the array becomes a mark, and nobody reads the hook
#guard forgotten (memo useMemo) == [some (.runs (.primitive .undefined) []), none, some (.runs (.startMemoize 6) [v 1]), some (.runs (.call []) [v 3])]
#guard forgotten (memo (.importSpecifier "useCallback" "react" "useCallback")) == [some (.runs (.primitive .undefined) []), none, some (.runs (.startMemoize 6) [v 1]), some (.gives (v 3))]
-- of another hook, or a `useMemo` that isn't React's, nothing is known
#guard forgotten (memo (.importSpecifier "useMemo" "./other" "useMemo")) == [none, none, none, none]
#guard forgotten (memo (.importSpecifier "useOther" "react" "useOther")) == [none, none, none, none]
#guard forgotten (memo (.moduleLocal "useMemo")) == [none, none, none, none]
-- an array that somebody else gets, too, has to stay, and so does a hook that is read twice
#guard forgotten (memo useMemo [i 7 (.propertyLoad (.name "length")) [4]]) == [some (.runs (.primitive .undefined) []), none, none, some (.runs (.call []) [v 3]), none]
#guard forgotten (memo useMemo [i 7 (.call []) [2]]) == [none, none, some (.runs (.startMemoize 6) [v 1]), some (.runs (.call []) [v 3]), none]

/-- How many calls `compile` leaves out when the function makes an array with `a` in it. -/
def dropped (f : Graph.Function Op Ask) : Option Nat :=
  let inner : Graph.Function Op Ask := {
    context := [v 1], returns := v 29, entry := 10
    blocks := [{ id := 10, instrs := [{ lvalue := v 21, action := .load (v 1) }, i 22 (.array [.one]) [21]], last := .return .implicit (v 22) }] }
  (compile {} (fun x => if x = 1 then some "a" else none) [(0, { f.numberInstructions with kind := .component }), (1, inner)]).toOption.bind fun c => (c.functions.lookup 0).map (·.dropped.size)

#guard dropped (memo useMemo) = some 1
#guard dropped (memo (.moduleLocal "useMemo")) = some 0

end Memo

end ReactCompiler.Code.Wrong
