/-!
# What a function does, apart from what its instructions do

Every pass works on functions in some *form*: as blocks with jumps between them, as a tree, or as text. What an instruction does (load a property, call something) is the same in each
of them, and most passes don't look at it. So the two are apart here:

- a `Meaning` says what the instructions do. For JavaScript that is lean-web's machine (`ReactCompiler.Code`). The proofs of most passes hold for every meaning.
- a `Form` says how a function is written, and which instruction comes next.

A run goes back and forth between the two: a function runs an instruction, that calls a function of the program, and so on. Whoever uses the functions is an instruction on its
way, too, at the bottom. So what holds for every such beginning holds whoever calls the functions, in any order and as often as they like (spec 001 FR2).
-/

namespace ReactCompiler

/-- How a call or an instruction ends: with a value, or with one that is thrown. -/
inductive End (Value : Type) where
  | value (v : Value)
  | thrown (v : Value)
deriving DecidableEq, Repr

/-- What one step of an instruction comes to. -/
inductive Progress (Going Value World Choice Fn : Type) where
  /-- It goes on. -/
  | next (g : Going)
  /-- It waits for something from outside; `none` where that can't come. -/
  | needs (k : Choice → Option Going)
  /-- It calls a function of the program, and goes on with `Meaning.back` when that has ended. -/
  | calls (f : Fn) (args : List Value) (w : World)
  | ends (e : End Value) (w : World)
  /-- Nothing is known of what comes here, and nothing is claimed. -/
  | stops

/-- What the instructions are, and what they do. -/
structure Meaning where
  /-- What an instruction does, without its operands: "add", "load the property x". -/
  Op : Type
  Value : Type
  /-- All there is beside the variables of the functions that are running: the store and the host. -/
  World : Type
  /-- An instruction on its way. -/
  Going : Type
  /-- What comes from outside. -/
  Choice : Type
  /-- The functions of the program, by name. Their bodies are no part of the meaning, so a pass can change them. -/
  Fn : Type
  /-- Questions about values that need no instruction: is it true, is it *null* or *undefined*, are the two the same. -/
  Ask : Type
  answer : Ask → List Value → Bool
  start : Op → List Value → World → Going
  step : Going → Progress Going Value World Choice Fn
  /-- How an instruction goes on when the function that it called has ended. -/
  back : Going → End Value → World → Going

/-- What a function that is running does next. -/
inductive Turn (M : Meaning) (Place : Type) where
  /-- It goes to another place without an instruction: a jump, or a copy from one variable to another. -/
  | goes (p : Place)
  | runs (op : M.Op) (args : List M.Value)
  | ends (e : End M.Value)
  /-- As `Progress.stops`. -/
  | stops

/-- A way to write the body of a function. -/
structure Form (M : Meaning) where
  Body : Type
  /-- Where a function is, and what its variables are. -/
  Place : Type
  enter : Body → List M.Value → Place
  turn : Body → Place → Turn M Place
  /-- Where it goes on when its instruction has ended. -/
  after : Body → Place → End M.Value → Place

variable {M : Meaning}

/-- The bodies of all functions. -/
abbrev Program (F : Form M) := M.Fn → F.Body

/-- What waits below: a function for its instruction, or an instruction for the function that it called. -/
inductive Layer (F : Form M) where
  | function (f : M.Fn) (p : F.Place)
  | instr (g : M.Going)

/-- What is running. -/
inductive Now (F : Form M) where
  | function (f : M.Fn) (p : F.Place) (w : M.World)
  | instr (g : M.Going)

structure Conf (F : Form M) where
  now : Now F
  below : List (Layer F)

/-- What one step of a run comes to. -/
inductive Stage (F : Form M) where
  | next (c : Conf F)
  | needs (g : M.Going) (k : M.Choice → Option (Conf F))
  | ended (e : End M.Value) (w : M.World)
  | stopped

section
variable {F : Form M} (P : Program F)

/-- What is below goes on. -/
def goesBack (e : End M.Value) (w : M.World) : List (Layer F) → Stage F
  | [] => .ended e w
  | .function f p :: below => .next ⟨.function f (F.after (P f) p e) w, below⟩
  | .instr g :: below => .next ⟨.instr (M.back g e w), below⟩

def step : Conf F → Stage F
  | ⟨.instr g, below⟩ => match M.step g with
    | .next g' => .next ⟨.instr g', below⟩
    | .needs k => .needs g fun x => (k x).map fun g' => ⟨.instr g', below⟩
    | .calls f args w => .next ⟨.function f (F.enter (P f) args) w, .instr g :: below⟩
    | .ends e w => goesBack P e w below
    | .stops => .stopped
  | ⟨.function f p w, below⟩ => match F.turn (P f) p with
    | .goes p' => .next ⟨.function f p' w, below⟩
    | .runs op args => .next ⟨.instr (M.start op args w), .function f p :: below⟩
    | .ends e => goesBack P e w below
    | .stops => .stopped

/-- What one sees of a run: that it waits for something from outside, and for what, or how it ended. -/
inductive Seen (M : Meaning) where
  | waits (g : M.Going)
  | ended (e : End M.Value) (w : M.World)

/-- With these choices, one after the other, the run comes to this. -/
inductive Shows : Conf F → List M.Choice → Seen M → Prop where
  | waits {c g k} (h : step P c = .needs g k) : Shows c [] (.waits g)
  | ended {c e w} (h : step P c = .ended e w) : Shows c [] (.ended e w)
  | next {c c' cs s} (h : step P c = .next c') (hr : Shows c' cs s) : Shows c cs s
  | choice {c g k x c' cs s} (h : step P c = .needs g k) (hx : k x = some c') (hr : Shows c' cs s) : Shows c (x :: cs) s

/-- Some steps without a choice. -/
inductive Steps : Nat → Conf F → Conf F → Prop where
  | zero {c} : Steps 0 c c
  | succ {n c c' c''} (h : step P c = .next c') (hr : Steps n c' c'') : Steps (n + 1) c c''

/-- With these choices the run goes on for ever, and asks for no more. -/
inductive Forever : Conf F → List M.Choice → Prop where
  | here {c} (h : ∀ n, ∃ c', Steps P n c c') : Forever c []
  | next {c c' cs} (h : step P c = .next c') (hr : Forever c' cs) : Forever c cs
  | choice {c g k x c' cs} (h : step P c = .needs g k) (hx : k x = some c') (hr : Forever c' cs) : Forever c (x :: cs)

end

/-- Whoever uses the functions sees the same of the second program as of the first one: whatever it does with them, and whatever comes from outside. Where the first one stops,
nothing is claimed. The two can be written in different forms. -/
def Same {F G : Form M} (P : Program F) (Q : Program G) : Prop :=
  ∀ (g : M.Going) (cs : List M.Choice),
    (∀ s, Shows P ⟨.instr g, []⟩ cs s → Shows Q ⟨.instr g, []⟩ cs s) ∧ (Forever P ⟨.instr g, []⟩ cs → Forever Q ⟨.instr g, []⟩ cs)

theorem Same.refl {F : Form M} (P : Program F) : Same P P := fun _ _ => ⟨fun _ h => h, fun h => h⟩

theorem Same.trans {F G H : Form M} {P : Program F} {Q : Program G} {R : Program H} (h : Same P Q) (h' : Same Q R) : Same P R := fun g cs =>
  ⟨fun s hs => (h' g cs).1 s ((h g cs).1 s hs), fun hs => (h' g cs).2 ((h g cs).2 hs)⟩

end ReactCompiler
