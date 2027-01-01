import ReactCompiler.Blocks.Parts
import ReactCompiler.Rules

/-!
# Functions that remember

What a tree does when its blocks are remembered (`remembering`). A function with blocks asks React for its cache when it begins. At the beginning of a block it looks into it. When there
is an entry for the block, and its dependencies were the same, the function can go on after the block, with what the block gave then.

React has the caches. It doesn't know who asks for one: it knows which component it renders, and it counts. The first call that asks gets the first cache of this component, the next one
the second, as an earlier render of the same instance has left them, or empty ones. Nobody else changes them. Which of these a call gets is left open, so a proof about these runs holds
whatever React does, and whenever it throws a cache away.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning}

/-- The variables that a block gives to what comes after it. -/
def outputs {Ask : Type} (s : Scope Ask) : List Nat := s.declarations.map (·.1.decl) ++ s.reassignments.map Place.decl

/-- The values of its dependencies, which are variables here. A property of a variable gets a variable of its own before the block. -/
def dependencies {Ask : Type} (s : Scope Ask) (vars : Vars M) : Option (List M.Value) :=
  match s.dependencies.all (·.path.isEmpty) with
  | true => vars.read (s.dependencies.map (·.place.decl))
  | false => none

/-! ## The cache of a call -/

/-- What a cache has of a block: the values of its dependencies, and those of its outputs. -/
structure Entry (M : Meaning) where
  deps : List M.Value
  gives : List (Option M.Value)

/-- For each block, by its number. -/
abbrev Cache (M : Meaning) := Nat → Option (Entry M)

namespace Cache

def empty : Cache M := fun _ => none

def set (κ : Cache M) (b : Nat) (e : Entry M) : Cache M := fun c => if c = b then some e else κ c

end Cache

/-- Several variables at once. -/
def _root_.ReactCompiler.Vars.setEach (vars : Vars M) : List Nat → List (Option M.Value) → Vars M
  | x :: xs, v :: vs => (vars.set x v).setEach xs vs
  | _, _ => vars

/-- The function is at the end of a block. -/
def leaves : At M → Option (Scope M.Ask × Vars M)
  | .inside (.stmts []) (.scope s :: _) vars => some (s, vars)
  | _ => none

/-- The cache after a step of its function: a block that ends leaves an entry. -/
def Cache.after (κ : Cache M) (p : At M) : Cache M :=
  match leaves p with
  | some (s, vars) => match dependencies s vars with
    | some deps => κ.set s.id ⟨deps, (outputs s).map vars⟩
    | none => κ
  | none => κ

/-- At the beginning of a block for which the cache has an entry with the same dependencies, the function goes on after the block. `same` says what counts as the same. -/
inductive Skips (same : M.Value → M.Value → Prop) (κ : Cache M) : Conf (Tree.form M) → Conf (Tree.form M) → Prop where
  | mk {f s body rest around vars w below deps e p} (he : κ s.id = some e) (hd : dependencies s vars = some deps) (hs : Pairs same e.deps deps)
      (hp : done (vars.setEach (outputs s) e.gives) (.scope s :: .stmts rest :: around) = .goes p) :
      Skips same κ ⟨.function f (.inside (.stmts (.scope s body :: rest)) around vars) w, below⟩ ⟨.function f p w, below⟩

/-! ## React's caches -/

/-- It has blocks, so it asks React for a cache when it begins. -/
def asks {Op Ask : Type} (f : Tree.Function Op Ask) : Bool := !(stmtsBlocks f.body).isEmpty

/-- By this React finds a cache: the world in which the component began, and how many calls had asked before. -/
structure Ticket (M : Meaning) where
  began : M.World
  number : Nat

structure Caches (M : Meaning) where
  /-- For the next call that asks in the component that React renders. -/
  next : Option (Ticket M) := none
  /-- The tickets of the running calls, the innermost first, each with the cache that the call has. -/
  now : List (Ticket M × Cache M) := []
  /-- What calls that have ended have left. -/
  left : Ticket M → Cache M → Prop := fun _ _ => False

section
variable (R : React M) (P : Program (Tree.form M))

/-- The ticket of a call that begins in `w`. When no component is running, this is one that React renders, and the count begins. -/
def Caches.ticket (k : Caches M) (below : List (Layer (Tree.form M))) (w : M.World) : Ticket M := match running R.component below, k.next with
  | true, some t => t
  | _, _ => ⟨w, 0⟩

/-- The caches after a step. A call that begins has got `κ`, and a call that asked for its cache leaves it when it ends. -/
def Caches.after (κ : Cache M) (k : Caches M) : Conf (Tree.form M) → Caches M
  | ⟨.instr g, b⟩ => match M.step g with
    | .calls f _ w =>
      let t := k.ticket R b w
      { k with next := some { t with number := if asks (P f) then t.number + 1 else t.number }, now := (t, κ) :: k.now }
    | _ => k
  | ⟨.function f p _, _⟩ => match k.now with
    | [] => k
    | (t, κ) :: now => match turn p with
      | .ends _ => { k with now, left := fun t' κ' => k.left t' κ' ∨ asks (P f) = true ∧ t' = t ∧ κ' = κ }
      | _ => { k with now := (t, κ.after p) :: now }

/-- What React gives to a call that begins with the next step: an empty cache, or one that a call with the same number has left in the same instance of the component. -/
def Caches.Gives (k : Caches M) (c : Conf (Tree.form M)) (κ : Cache M) : Prop :=
  ∀ g, c.now = .instr g → ∀ f vs w, M.step g = .calls f vs w →
    κ = .empty ∨ asks (P f) = true ∧ ∃ u, k.left ⟨u, (k.ticket R c.below w).number⟩ κ ∧ R.near u (k.ticket R c.below w).began

/-- A function asks for a cache, and React renders nothing. That throws. -/
def Caches.Refuses (k : Caches M) (c : Conf (Tree.form M)) : Prop :=
  ∃ g f vs w, c.now = .instr g ∧ M.step g = .calls f vs w ∧ asks (P f) = true ∧ ¬R.near (k.ticket R c.below w).began (k.ticket R c.below w).began

/-- The runs of a program whose functions remember what their blocks gave. Nothing is known of them where React refuses a cache. -/
def remembering (same : M.Value → M.Value → Prop) : Runs M where
  State := Conf (Tree.form M) × Caches M
  start g := (⟨.instr g, []⟩, {})
  next c c' := (∃ κ, c.2.Gives R P c.1 κ ∧ step P c.1 = .next c'.1 ∧ c'.2 = c.2.after R P κ c.1) ∨
    ∃ t κ now, c.2.now = (t, κ) :: now ∧ Skips same κ c.1 c'.1 ∧ c'.2 = c.2
  waits c g := ∃ k, step P c.1 = .needs g k
  gets c x c' := ∃ g k, step P c.1 = .needs g k ∧ k x = some c'.1 ∧ c'.2 = c.2
  ends c e w := step P c.1 = .ended e w
  stops c := step P c.1 = .stopped ∨ c.2.Refuses R P c.1

theorem remembering_moves (same : M.Value → M.Value → Prop) : (remembering R P same).Moves := fun (c, k) => by
  cases h : step P c with
  | next c' => exact .inl ⟨(c', k.after R P .empty c), .inl ⟨.empty, fun _ _ _ _ _ _ => .inl rfl, h, rfl⟩⟩
  | needs g l => exact .inr (.inl ⟨_, .waits ⟨l, h⟩⟩)
  | ended e w => exact .inr (.inl ⟨_, .ended h⟩)
  | stopped => exact .inr (.inr (.inl h))

end

end ReactCompiler.Blocks
