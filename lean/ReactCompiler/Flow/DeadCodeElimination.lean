import ReactCompiler.Flow.EliminateRedundantPhi

/-!
# deadCodeElimination

An instruction is left out when nobody uses what it writes and it does nothing else (`DeadCodeElimination.ts`). Which instructions do nothing else is up to `Knows.idle`: they end by themselves,
and what they leave behind is garbage.

Some things are different from the original:

- It leaves out more instructions, such as `a.b` or `a + b`. In JavaScript these can call a function of the program, or throw.
- It takes the names that nobody uses out of a pattern. Then a property isn't read any more.
- It leaves out captured variables that the function doesn't use. Here they stay, since whoever makes the function gives a value for each.
-/

namespace ReactCompiler

namespace DeadCodeElimination

open Graph

variable {Op Ask : Type}

/-- The variables that are used: their versions, and the variables of the source with a name. -/
structure Used where
  ids : Std.TreeSet Nat := {}
  decls : Std.TreeSet Nat := {}

variable (idle : Op → Bool) (named : Nat → Bool)

def Used.add (u : Used) (x : Place) : Used := { ids := u.ids.insert x.id, decls := if named x.decl then u.decls.insert x.decl else u.decls }

def Used.hasId (u : Used) (x : Place) : Bool := u.ids.contains x.id

/-- This version is used, or another one of the same variable. -/
def Used.has (u : Used) (x : Place) : Bool := u.hasId x || u.decls.contains x.decl

/-- It can be left out if nobody uses its value. -/
def canGo (u : Used) (a : Action Op) : Bool := match a with
  | .load _ => true
  | .declare _ x => !u.has x
  | .store k x _ => if k = .reassign then !u.hasId x else !u.has x
  | .op o _ k targets => idle o && targets.all fun x => if k = .reassign then !u.hasId x else !u.has x

/-- The value of an expression stays. -/
def isValue (b : Block Op Ask) (rest : List (Instr Op)) : Bool := b.kind != .block && rest.isEmpty

def useInstrs (b : Block Op Ask) : List (Instr Op) → Used → Used
  | [], u => u
  | i :: rest, u =>
    let u := useInstrs b rest u
    if isValue b rest then i.action.reads.foldl (Used.add named) (u.add named i.lvalue)
    else if u.has i.lvalue || !canGo idle u i.action then
      let u := u.add named i.lvalue
      match i.action with
      -- What a variable begins with is only used when this version of it is.
      | .store k x y => if k = .reassign || u.hasId x then u.add named y else u
      | a => a.reads.foldl (Used.add named) u
    else u

def useBlock (b : Block Op Ask) (u : Used) : Used :=
  let u := useInstrs idle named b b.instrs (b.last.places.foldl (Used.add named) u)
  b.phis.foldl (fun u φ => if u.has φ.place then φ.operands.foldl (fun u (_, x) => u.add named x) u else u) u

/-- Goes through the blocks from the end to the beginning, again as long as it finds more. -/
def rounds (blocks : List (Block Op Ask)) : Nat → Used → Used
  | 0, u => u
  | n + 1, u =>
    let new := blocks.foldr (useBlock idle named) u
    if u.ids.size < new.ids.size then rounds blocks n new else new

def keep (b : Block Op Ask) (u : Used) : List (Instr Op) → List (Instr Op)
  | [] => []
  | i :: rest => if !u.has i.lvalue then keep b u rest else
    (match i.action with
      | .store k x _ => if !isValue b rest && k != .reassign && !u.hasId x then { i with action := .declare k x } else i
      | _ => i) :: keep b u rest

end DeadCodeElimination

open DeadCodeElimination in
/-- One function, without the check. `named` says which variables have a name in the source, and `needed` are some that somebody else uses. -/
def Graph.Function.deadCodeElimination {Op Ask : Type} (idle : Op → Bool) (named : Nat → Bool) (f : Graph.Function Op Ask) (needed : List Nat := []) : Graph.Function Op Ask :=
  let u := rounds idle named f.blocks (f.places.length + 1) { ids := .ofList needed }
  { f with blocks := f.blocks.map fun b => { b with phis := b.phis.filter fun φ => u.has φ.place, instrs := keep b u b.instrs } }

section
variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask]

/-- `named` says for each function which variables have a name in the source. -/
def deadCodeElimination (N : Knows M.Op M.Ask) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) : Program (Graph.form M) := fun f =>
  Graph.checked N true (P f) (Graph.Function.deadCodeElimination N.idle (named f) (P f))

/-- spec 002 FR1 -/
theorem DeadCodeElimination.correct {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (named : M.Fn → Nat → Bool) (P : Program (Graph.form M)) :
    Correct mem L P (deadCodeElimination N named P) := Graph.checked_correct true hN P _

end

end ReactCompiler
