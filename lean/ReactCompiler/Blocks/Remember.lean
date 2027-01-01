import ReactCompiler.Safe
import ReactCompiler.Flow.Tree

/-!
# Functions that remember

What a tree does when its blocks are remembered (`remembering`). At the beginning of a block the function looks into its cache. When there is an entry for the block, and its
dependencies were the same, the function can go on after the block, with what the block gave then.

React has the cache. A call gets what an earlier call of the same function has left, one for the same instance of the component, or an empty one. Nobody else changes it. Which of
these it gets is left open, so a proof about these runs holds whatever React does, and whenever it throws a cache away.
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning}

/-- The variables that a block gives to what comes after it. -/
def outputs {Ask : Type} (s : Scope Ask) : List Nat := s.declarations.map (·.1.decl) ++ s.reassignments.map Place.decl

/-- The values of its dependencies, which are variables here. A property of a variable gets a variable of its own before the block. -/
def dependencies {Ask : Type} (s : Scope Ask) (vars : Vars M) : Option (List M.Value) :=
  match s.dependencies.all (·.path.isEmpty) with
  | true => vars.read (s.dependencies.map (·.place.decl))
  | false => none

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

/-- The caches of all functions, each with the world that its call began in. -/
structure Caches (M : Meaning) where
  /-- Those that the running calls have, the innermost first. -/
  now : List (M.World × Cache M) := []
  /-- Those that ended calls of a function have left. -/
  left : M.Fn → M.World → Cache M → Prop := fun _ _ _ => False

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

/-- The caches after a step. A call that begins has got `κ`, and a call that ends leaves its cache. -/
def Caches.after (κ : Cache M) (k : Caches M) : Conf (Tree.form M) → Caches M
  | ⟨.instr g, _⟩ => match M.step g with
    | .calls _ _ w => { k with now := (w, κ) :: k.now }
    | _ => k
  | ⟨.function f p _, _⟩ => match k.now with
    | [] => k
    | (u, κ) :: now => match turn p with
      | .ends _ => { now, left := fun h v κ' => k.left h v κ' ∨ h = f ∧ v = u ∧ κ' = κ }
      | _ => { k with now := (u, κ.after p) :: now }

section
-- whether a call that begins in the second world is for the same instance of the component as one that began in the first
variable (near : M.World → M.World → Prop)

/-- What React gives to a call that begins with the next step: an empty cache, or one that an earlier call of the same function for the same instance has left. -/
def Caches.Gives (k : Caches M) (c : Conf (Tree.form M)) (κ : Cache M) : Prop :=
  ∀ g, c.now = .instr g → ∀ f vs w, M.step g = .calls f vs w → κ = .empty ∨ ∃ u, k.left f u κ ∧ near u w

/-- At the beginning of a block for which the cache has an entry with the same dependencies, the function goes on after the block. `same` says what counts as the same. -/
inductive Skips (same : M.Value → M.Value → Prop) : Conf (Tree.form M) × Caches M → Conf (Tree.form M) × Caches M → Prop where
  | mk {f s body rest around vars w below k u κ now deps e p} (hk : k.now = (u, κ) :: now) (he : κ s.id = some e) (hd : dependencies s vars = some deps)
      (hs : Pairs same e.deps deps) (hp : done (vars.setEach (outputs s) e.gives) (.scope s :: .stmts rest :: around) = .goes p) :
      Skips same (⟨.function f (.inside (.stmts (.scope s body :: rest)) around vars) w, below⟩, k) (⟨.function f p w, below⟩, k)

/-- The runs of a program whose functions remember what their blocks gave. -/
def remembering (same : M.Value → M.Value → Prop) (P : Program (Tree.form M)) : Runs M where
  State := Conf (Tree.form M) × Caches M
  start g := (⟨.instr g, []⟩, {})
  next c c' := (∃ κ, c.2.Gives near c.1 κ ∧ step P c.1 = .next c'.1 ∧ c'.2 = c.2.after κ c.1) ∨ Skips same c c'
  waits c g := ∃ k, step P c.1 = .needs g k
  gets c x c' := ∃ g k, step P c.1 = .needs g k ∧ k x = some c'.1 ∧ c'.2 = c.2
  ends c e w := step P c.1 = .ended e w
  stops c := step P c.1 = .stopped

theorem remembering_moves (same : M.Value → M.Value → Prop) (P : Program (Tree.form M)) : (remembering near same P).Moves := fun (c, k) => by
  cases h : step P c with
  | next c' => exact .inl ⟨(c', k.after .empty c), .inl ⟨.empty, fun _ _ _ _ _ _ => .inl rfl, h, rfl⟩⟩
  | needs g l => exact .inr (.inl ⟨_, .waits ⟨l, h⟩⟩)
  | ended e w => exact .inr (.inl ⟨_, .ended h⟩)
  | stopped => exact .inr (.inr h)

end

end ReactCompiler.Blocks
