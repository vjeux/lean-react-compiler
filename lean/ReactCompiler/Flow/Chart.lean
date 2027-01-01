import ReactCompiler.Flow.Simulation
import ReactCompiler.Flow.Tree

/-!
# Charts: a function as points with arrows between them

Where the graph and the tree are at any time is a point of the program, which doesn't depend on a run, and what the variables are. What happens at a point is one of a few things. So both can
be drawn as a chart, and a statement about two charts is one about all kinds of functions: two graphs, two trees, or a graph and a tree.

`Chart.Draws` says that a chart shows a function as it is: turn by turn the same happens.
-/

namespace ReactCompiler

namespace Chart

/-- Where a variable gets its value from. -/
inductive Source where
  | var (x : Nat)
  | undefined
  | nothing
deriving DecidableEq, Repr

/-- An arrow to a point. On the way some variables get their values, all at once. When there are two for a variable, the first one counts. -/
structure Edge (Point : Type) where
  moves : List (Nat × Source) := []
  to : Point

/-- What happens at a point. -/
inductive Act (Op Ask Point : Type) where
  | stops
  | returns (x : Source)
  | throws (x : Nat)
  | goes (next : Edge Point)
  | asks (ask : Ask) (x : Nat) (yes no : Edge Point)
  /-- Goes the way of the first variable whose value is the same as that of `x`. -/
  | picks (ask : Ask) (x : Nat) (arms : List (Nat × Edge Point)) (otherwise : Edge Point)
  /-- Runs an instruction, and writes `result` and `targets`. `caught` is where it goes when the instruction throws, with the variable for what was thrown. -/
  | runs (op : Op) (args : List Nat) (result : Nat) (targets : List Nat) (next : Point) (caught : Option (Option Nat × Edge Point))

end Chart

structure Chart (Op Ask Point : Type) where
  params : List Nat
  start : Chart.Edge Point
  act : Point → Chart.Act Op Ask Point

namespace Chart

variable {M : Meaning} {Point : Type}

def Source.get (vars : Vars M) : Source → Option M.Value
  | .var x => vars x
  | .undefined => M.undefined
  | .nothing => none

def move (moves : List (Nat × Source)) (vars : Vars M) : Vars M := fun x => match moves.lookup x with
  | some s => s.get vars
  | none => vars x

theorem move_nil (vars : Vars M) : move [] vars = vars := rfl

theorem move_cons (x : Nat) (s : Source) (moves : List (Nat × Source)) (vars : Vars M) : move ((x, s) :: moves) vars = (move moves vars).set x (s.get vars) := by
  funext y
  simp only [move, Vars.set, List.lookup_cons]
  by_cases h : y = x
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h, ite_eq_right h]

/-- Writes a variable, if there is one. -/
def bind (vars : Vars M) (x : Option Nat) (v : M.Value) : Vars M := match x with
  | some x => vars.set x v
  | none => vars

/-- Where a run of a chart is. -/
inductive At (M : Meaning) (Point : Type) where
  | inside (p : Point) (vars : Vars M)
  | ends (e : End M.Value)
  | stops

def At.map (k : M.Value → M.Value) : At M Point → At M Point
  | .inside p vars => .inside p (vars.map k)
  | .ends e => .ends (e.map k)
  | .stops => .stops

def Edge.enter (e : Edge Point) (vars : Vars M) : At M Point := .inside e.to (move e.moves vars)

variable (c : Chart M.Op M.Ask Point)

def turn : At M Point → Turn M (At M Point)
  | .stops => .stops
  | .ends e => .ends e
  | .inside p vars => match c.act p with
    | .stops => .stops
    | .returns s => match s.get vars with
      | some v => .ends (.value v)
      | none => .stops
    | .throws x => match vars x with
      | some v => .ends (.thrown v)
      | none => .stops
    | .goes e => .goes (e.enter vars)
    | .asks ask x yes no => match vars x with
      | some v => .goes (if M.answer ask [v] then yes.enter vars else no.enter vars)
      | none => .stops
    | .picks ask x arms otherwise => match (vars x).bind fun v => vars.pick ask v otherwise arms with
      | some e => .goes (e.enter vars)
      | none => .stops
    | .runs op args _ _ _ _ => match vars.read args with
      | some vs => .runs op vs
      | none => .stops

def after : At M Point → End M.Value → At M Point
  | .inside p vars, e => match c.act p with
    | .runs _ _ result targets next caught => match e with
      | .value v => .inside next ((vars.finish v targets).2.set result (vars.finish v targets).1)
      | .thrown v => match caught with
        | some (x, e) => e.enter (bind vars x v)
        | none => .ends (.thrown v)
    | _ => .stops
  | _, _ => .stops

theorem runs_map {c : Chart M.Op M.Ask Point} {q : At M Point} (k : M.Value → M.Value) {op : M.Op} {vs : List M.Value} (h : c.turn q = .runs op vs) :
    ∃ op vs, c.turn (q.map k) = .runs op vs := by
  cases q with
  | ends | stops => cases h
  | inside p vars =>
    simp only [turn] at h
    simp only [At.map, turn]
    cases hp : c.act p <;> simp only [hp] at h <;> (try split at h) <;> cases h
    rename_i hr
    have : ∀ {xs vs}, vars.read xs = some vs → ∃ ws, (vars.map k).read xs = some ws := by
      intro xs
      induction xs with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons x xs ih =>
        intro vs h
        simp only [Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨v, hx, vs', hxs, _⟩ := h
        obtain ⟨ws, hw⟩ := ih hxs
        exact ⟨k v :: ws, by simp only [Vars.read, hw, Vars.map, hx, Option.map_some, Option.bind_some]⟩
    obtain ⟨ws, hw⟩ := this hr
    exact ⟨op, ws, by simp only [hw]⟩

theorem turn_runs {c : Chart M.Op M.Ask Point} {p : Point} {vars : Vars M} {op : M.Op} {vs : List M.Value} (h : c.turn (.inside p vars) = .runs op vs) :
    ∃ args result targets next caught, c.act p = .runs op args result targets next caught := by
  simp only [turn] at h
  cases hp : c.act p <;> simp only [hp] at h <;> (try split at h) <;> cases h
  exact ⟨_, _, _, _, _, rfl⟩

/-- What a chart does. -/
def form (M : Meaning) (Point : Type) : Form M where
  Body := Chart M.Op M.Ask Point
  Place := At M Point
  enter c args := c.start.enter (Vars.empty.setAll c.params args)
  turn c := c.turn
  after c := c.after
  map := At.map

end Chart

end ReactCompiler
