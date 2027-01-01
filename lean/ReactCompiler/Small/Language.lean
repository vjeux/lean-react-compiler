import ReactCompiler.Code.Memory

/-!
# A small language

With objects, state, effects and an outside, as small as it can be, so that one can look at a whole program with all its runs: what the theorems about blocks ask for can be met
(`Small.likeness_lawful`, `Small.footing_lawful`, `Small.sweeps`), and for each rule there is a program that comes out wrong without it (`ReactCompiler.Small.Rules`).

There are five numbers, objects with numbered fields, and functions. React is a part of the host: `state` is its `useState`, and `effect` its `useEffect`, for one component.
Somebody else has to call the component (`react`).
-/

namespace ReactCompiler.Small

open Facts.Memory (Holds)
open Code

/-! ## Values -/

inductive Num where
  | zero | negZero | one | inf | negInf
deriving DecidableEq, Repr

/-- `1 / n` -/
def Num.over : Num → Num
  | .zero => .inf
  | .negZero => .negInf
  | .one => .one
  | .inf => .zero
  | .negInf => .negZero

inductive Value where
  | undef
  | bool (b : Bool)
  | num (n : Num)
  /-- An object, by its place in the store. -/
  | ref (r : Nat)
deriving DecidableEq, Repr

namespace Value

def on (s : Nat → Nat) : Value → Value
  | .ref r => .ref (s r)
  | v => v

def refs : Value → List Nat
  | .ref r => [r]
  | _ => []

instance : Holds Value where
  on := on
  refs := refs
  on_id v := by cases v <;> rfl
  on_on s t v := by cases v <;> rfl
  on_congr {s t v} h := by cases v <;> first | rfl | exact congrArg Value.ref (h _ List.mem_cons_self)
  refs_on s v := by cases v <;> rfl

/-- `v === w`: 0 and -0 are the same. -/
def is : Value → Value → Bool
  | .num .zero, .num .negZero | .num .negZero, .num .zero => true
  | v, w => decide (v = w)

def truthy : Value → Bool
  | .undef | .num .zero | .num .negZero => false
  | .bool b => b
  | _ => true

end Value

/-! ## Worlds -/

/-- All that isn't an object: what the host and React keep. -/
structure Rest where
  /-- Something that the host tells everybody who asks, as `location.href`. -/
  who : Num := .zero
  /-- The instance of a component that React renders. -/
  react : Option Nat := none
  /-- What `state` has kept. -/
  kept : List Value := []
  /-- What `effect` had the last time. -/
  deps : List (List Value) := []
  log : List Value := []
deriving DecidableEq, Repr

instance : Holds Rest where
  on s a := ⟨a.who, a.react, Holds.on s a.kept, Holds.on s a.deps, Holds.on s a.log⟩
  refs a := Holds.refs a.kept ++ (Holds.refs a.deps ++ Holds.refs a.log)
  on_id a := by simp only [Holds.on_id]
  on_on s t a := by simp only [Holds.on_on]
  on_congr {s t a} h := by
    rw [Holds.on_congr fun r hr => h r (List.mem_append_left _ hr), Holds.on_congr fun r hr => h r (List.mem_append_right _ (List.mem_append_left _ hr)),
      Holds.on_congr fun r hr => h r (List.mem_append_right _ (List.mem_append_right _ hr))]
  refs_on s a := by simp only [Holds.refs_on, List.map_append]

structure Raw where
  /-- What is in each object. -/
  store : List (List Value) := []
  rest : Rest := {}
deriving DecidableEq, Repr

/-- Nothing in it has an object that isn't there. -/
def Raw.whole (w : Raw) : Bool := w.store.all (fun xs => (Holds.refs xs).all (Nat.blt · w.store.length)) && (Holds.refs w.rest).all (Nat.blt · w.store.length)

def World := { w : Raw // w.whole = true }

instance : DecidableEq World := inferInstanceAs (DecidableEq { w : Raw // w.whole = true })

abbrev World.store (w : World) : List (List Value) := w.1.store
abbrev World.rest (w : World) : Rest := w.1.rest

def World.empty : World := ⟨{}, rfl⟩

/-- This world. It's only asked for where nothing in it has an object that isn't there. -/
def World.of (w : Raw) : World := match h : w.whole with
  | true => ⟨w, h⟩
  | false => .empty

theorem World.of_whole {w : Raw} (h : w.whole = true) : World.of w = ⟨w, h⟩ := by
  unfold World.of
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

/-! ## Instructions -/

inductive Op where
  | lit (n : Num)
  /-- `{0: a, 1: b}` -/
  | make
  /-- `<p>{a}{b}</p>`: an object, too. -/
  | jsx
  /-- A function that captures `a` and `b`: an object that has them. -/
  | closure
  /-- `new Empty(a)`: an object that doesn't have `a`. -/
  | empty
  /-- `a[i]` -/
  | get (i : Nat)
  /-- `a[i] = b` -/
  | put (i : Nat)
  /-- `a === b` -/
  | is
  /-- `1 / a` -/
  | over
  /-- `f(a, b)` -/
  | call (f : Nat)
  /-- Writes to the log. -/
  | print
  /-- Tells the host what to say from now on. -/
  | name
  /-- What the host says. -/
  | who
  /-- React renders this instance from now on, or nothing. -/
  | react (i : Option Nat)
  /-- Waits for a number from outside. -/
  | ask
  /-- `useState(a)[0]` -/
  | state
  /-- `useEffect(() => print(1), [a, b])` -/
  | effect
deriving DecidableEq, Repr

inductive Task where
  | run (op : Op) (args : List Value)
  | gives (e : End Value)
deriving DecidableEq

def endOn (s : Nat → Nat) : End Value → End Value := End.map (Holds.on s)

instance : Holds Task where
  on s
    | .run op vs => .run op (Holds.on s vs)
    | .gives e => .gives (endOn s e)
  refs
    | .run _ vs => Holds.refs vs
    | .gives e => Holds.refs e.val
  on_id t := by cases t with
    | run => simp only [Holds.on_id]
    | gives e => cases e <;> exact congrArg Task.gives (congrArg _ (Holds.on_id _))
  on_on s t x := by cases x with
    | run => simp only [Holds.on_on]
    | gives e => cases e <;> exact congrArg Task.gives (congrArg _ (Holds.on_on _ _ _))
  on_congr {s t x} h := by cases x with
    | run => simp only [Holds.on_congr h]
    | gives e => cases e <;> exact congrArg Task.gives (congrArg _ (Holds.on_congr h))
  refs_on s x := by cases x with
    | run => exact Holds.refs_on _ _
    | gives e => cases e <;> exact Holds.refs_on _ _

structure Going where
  task : Task
  world : World
deriving DecidableEq

/-- What an instruction does. -/
inductive Did where
  /-- It has this value, and only what the host keeps has changed. -/
  | gives (v : Value) (a : Rest)
  /-- It makes an object. -/
  | makes (xs : List Value)
  /-- It changes an object. -/
  | puts (r : Nat) (xs : List Value)
  | calls (f : Nat) (vs : List Value)
  | asks
  | stops

def act (w : World) : Op → List Value → Did
  | .lit n, [] => .gives (.num n) w.rest
  | .make, vs | .jsx, vs | .closure, vs => .makes vs
  | .empty, _ => .makes []
  | .get i, [.ref r] => match w.store[r]? with
    | some xs => .gives (xs[i]?.getD .undef) w.rest
    | none => .stops
  | .put i, [.ref r, v] => match w.store[r]? with
    | some xs => .puts r (xs.set i v)
    | none => .stops
  | .is, [v, u] => .gives (.bool (v.is u)) w.rest
  | .over, [.num n] => .gives (.num n.over) w.rest
  | .call f, vs => .calls f vs
  | .print, vs => .gives .undef { w.rest with log := w.rest.log ++ vs }
  | .name, [.num n] => .gives .undef { w.rest with who := n }
  | .who, [] => .gives (.num w.rest.who) w.rest
  | .react i, [] => .gives .undef { w.rest with react := i }
  | .ask, [] => .asks
  | .state, [v] => match w.rest.kept with
    | [] => .gives v { w.rest with kept := [v] }
    | u :: _ => .gives u w.rest
  | .effect, vs => if w.rest.deps = [vs] then .gives .undef w.rest else .gives .undef { w.rest with deps := [vs], log := w.rest.log ++ [.num .one] }
  | _, _ => .stops

def Did.progress (w : World) : Did → Progress Going Value World Num Nat
  | .gives v a => .ends (.value v) (.of ⟨w.store, a⟩)
  | .makes xs => .ends (.value (.ref w.store.length)) (.of ⟨w.store ++ [xs], w.rest⟩)
  | .puts r xs => .ends (.value .undef) (.of ⟨w.store.set r xs, w.rest⟩)
  | .calls f vs => .calls f vs w
  | .asks => .needs fun n => some ⟨.gives (.value (.num n)), w⟩
  | .stops => .stops

def Going.move (g : Going) : Progress Going Value World Num Nat := match g.task with
  | .run op vs => (act g.world op vs).progress g.world
  | .gives e => .ends e g.world

def Going.whole (g : Going) : Bool := (Holds.refs g.task).all (Nat.blt · g.world.store.length)

/-- Nothing is said of an instruction that has an object which isn't there. -/
def Going.step (g : Going) : Progress Going Value World Num Nat := match g.whole with
  | true => g.move
  | false => .stops

@[reducible] def lang : Meaning where
  Op := Op
  Value := Value
  World := World
  Going := Going
  Choice := Num
  Fn := Nat
  Ask := Unit
  answer _ vs := (vs.headD .undef).truthy
  undefined := .undef
  parts _ := []
  start op vs w := ⟨.run op vs, w⟩
  step := Going.step
  back _ e w := ⟨.gives e, w⟩

/-- Its objects. -/
@[reducible] def mem : Memory lang where
  Ref := Nat
  Cell := List Value
  Rest := Small.Rest
  cell (w : World) r := w.store[r]?
  rest (w : World) := w.rest
  world (g : Going) := g.world
  onValue s (v : Value) := Holds.on (X := Value) s v
  onCell s (x : List Value) := Holds.on (X := List Value) s x
  onRest s (a : Small.Rest) := Holds.on (X := Small.Rest) s a
  onWaiting s (g : Going) := { g with task := Holds.on s g.task }

end ReactCompiler.Small
