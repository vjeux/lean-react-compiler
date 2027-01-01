import ReactCompiler.Choose.Trees
import ReactCompiler.Code.Instruction
import ReactCompiler.Flow.Forget
import ReactCompiler.Flow.Live
import ReactCompiler.Rules

/-!
# Which calls are `useMemo` and `useCallback`

`what g dropped` says for a function of the source what its instructions are when React has forgotten (`ReactCompiler.Graph.Forget`), and that is what is taken for granted of React:

- a call of `useMemo(f, deps)` can give the value of `f()`,
- a call of `useCallback(f, deps)` can give `f`,
- what is only there for such a call doesn't have to be there: the array, since React compares what is in it with what was in the last one, and the read of `useMemo` itself.

These are React's when they're imported from it, or when nobody has declared them. `dropped` are the calls for which that is used.

`role` says what the new instructions are for the Rules of React. That is asked of the program, too: what went to `useMemo` went to a hook, so nobody changes it after that, and nobody changes
what came back.
-/

namespace ReactCompiler.Code

open Std (TreeMap TreeSet)
open Graph (Instr Fair)

inductive Memoizer where
  | useMemo | useCallback
deriving DecidableEq, Repr

namespace Forget

def memoizer? : String → Option Memoizer
  | "useMemo" => some .useMemo
  | "useCallback" => some .useCallback
  | _ => none

/-- The hook that a variable from outside is. -/
def hookOf : Global → Option Memoizer
  | .importSpecifier _ "react" x | .global x => memoizer? x
  | _ => none

/-- All that React exports. -/
def isReact : Global → Bool
  | .importDefault _ m | .importNamespace _ m => m == "react"
  | .global x => x == "React"
  | _ => false

structure Found where
  /-- The instruction that gives a variable its value, when there is only one. -/
  from_ : TreeMap Nat (Option (Action Op)) := {}
  /-- How often a variable is read. -/
  reads : TreeMap Nat Nat := {}
  /-- The variables whose values a variable gets. -/
  copies : TreeMap Nat (List Nat) := {}

def find (g : Graph.Function Op Ask) : Found :=
  let read (s : Found) (x : Place) : Found := { s with reads := s.reads.insert x.id (s.reads.getD x.id 0 + 1) }
  let write (s : Found) (x : Place) (a : Option (Action Op)) : Found := { s with from_ := s.from_.insert x.id (if s.from_.contains x.id then none else a) }
  let s := (g.context ++ g.params.map (·.place)).foldl (write · · none) {}
  g.blocks.foldl (init := s) fun s b =>
    let s := b.phis.foldl (fun s φ => φ.operands.foldl (fun s (_, x) => read s x) (write s φ.place none)) s
    let s := b.instrs.foldl (fun s i => i.action.targets.foldl (write · · none) (i.action.reads.foldl read (write s i.lvalue (some i.action)))) s
    let s := b.instrs.foldl (fun s i => match i.action with | .store _ x y => { s with copies := s.copies.insert x.id (y.id :: s.copies.getD x.id []) } | _ => s) s
    b.last.operands.foldl read (b.last.places.foldl (write · · none) s)

def Found.hook? (s : Found) (c : Place) : Option Memoizer := match s.from_[c.id]?.join with
  | some (.op (.loadGlobal b _) ..) => hookOf b
  | some (.op (.propertyLoad (.name p)) [o] ..) => match s.from_[o.id]?.join with
    | some (.op (.loadGlobal b _) ..) => if isReact b then memoizer? p else none
    | _ => none
  | _ => none

def isPlain (items : List Item) : Bool := items.all (· == .one)

/-- The hook that an instruction calls, with its arguments. -/
def called? (s : Found) (i : Instr Op) : Option (Memoizer × Place × List Place) := match i.action with
  | .op (.call items) (c :: f :: more) _ [] | .op (.methodCall items) (_ :: c :: f :: more) _ [] => if isPlain items then (s.hook? c).map (·, f, more) else none
  | _ => none

/-- What is only there for one of these calls. -/
structure Only where
  /-- The array, with the variable that the call writes. -/
  lists : TreeMap Nat Nat := {}
  /-- The hook, and the object that it's read from. -/
  hooks : TreeSet Nat := {}

def only (s : Found) (g : Graph.Function Op Ask) (dropped : TreeSet Nat) : Only := g.blocks.foldl (init := {}) fun o b => b.instrs.foldl (init := o) fun o i =>
  if !dropped.contains i.lvalue.id then o else match called? s i with
  | none => o
  | some (_, _, more) =>
  let isRead (x : Place) (n : Nat) : Bool := s.reads[x.id]? == some n
  let o := match more with
    | ds :: _ => match s.from_[ds.id]?.join with
      | some (.op (.array items) _ _ []) => if isPlain items && isRead ds 1 then { o with lists := o.lists.insert ds.id i.lvalue.id } else o
      | _ => o
    | [] => o
  match i.action with
  | .op (.call _) (c :: _) .. => if isRead c 1 then { o with hooks := o.hooks.insert c.id } else o
  | .op (.methodCall _) (x :: c :: _) .. => if isRead c 1 && isRead x 2 then { o with hooks := (o.hooks.insert c.id).insert x.id } else o
  | _ => o

/-- The instruction that is there when React has forgotten. -/
def instead (s : Found) (only : Only) (dropped : TreeSet Nat) (i : Instr Op) : Option (Forgotten Op) := match called? s i with
  | some (h, f, _) => if dropped.contains i.lvalue.id then some (match h with
      | .useMemo => .runs (.call []) [f]
      | .useCallback => .gives f) else none
  | none => match i.action with
    | .op (.array _) xs _ [] => only.lists[i.lvalue.id]?.map fun n => .runs (.startMemoize n) xs
    | .op (.loadGlobal ..) _ _ _ | .op (.propertyLoad _) _ _ _ => if only.hooks.contains i.lvalue.id then some (.runs (.primitive .undefined) []) else none
    | _ => none

def what (g : Graph.Function Op Ask) (dropped : TreeSet Nat) : Instr Op → Option (Forgotten Op) :=
  if dropped.isEmpty then fun _ => none else
  let s := find g
  instead s (only s g dropped) dropped

/-- The functions that went to one of these hooks: by their own numbers, and by the variables that they're in. -/
def went (g : Graph.Function Op Ask) (dropped : TreeSet Nat) : TreeSet Nat × TreeSet Nat :=
  let s := find g
  g.blocks.foldl (init := ({}, {})) fun o b => b.instrs.foldl (init := o) fun (fns, vars) i => match called? s i with
    | some (_, f, _) => if !dropped.contains i.lvalue.id then (fns, vars) else match s.from_[f.id]?.join with
      | some (.op (.function fn _) ..) => if s.reads[f.id]? == some 1 then (fns.insert fn, vars.insert f.decl) else (fns, vars)
      | _ => (fns, vars)
    | none => (fns, vars)

/-- What an instruction is for the rules of React. A function that is written where it goes to `useMemo` is React's from then on, with all that it captures. So is the value of a call of it. Both are
what JSX is for the rules: nobody changes what went into it, or the value. `other` says it of all other instructions. -/
def role (went : TreeSet Nat × TreeSet Nat) (other : Action Op → Rules.Role) (a : Action Op) : Rules.Role := match a with
  | .op (.function fn _) .. => if went.1.contains fn then .shows else other a
  | .op (.call []) [f] .. => if went.2.contains f.decl then .shows else other a
  | _ => other a

/-- No new instruction reads what the old one didn't read. -/
theorem fair (g : Graph.Function Op Ask) (dropped : TreeSet Nat) : Fair (what g dropped) := by
  intro i k h
  unfold what at h
  split at h
  · cases h
  unfold instead at h
  dsimp only at h
  split at h
  · rename_i m f more hc
    unfold called? at hc
    split at h <;> cases h
    split at hc
    · rename_i ha
      split at hc
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hc
        cases e
        cases m with
        | useMemo => exact ⟨_, _, _, _, ha, fun x hx => by cases List.mem_singleton.1 hx; simp⟩
        | useCallback => show i.action.targets = []; rw [ha]; rfl
      · cases hc
    · rename_i ha
      split at hc
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hc
        cases e
        cases m with
        | useMemo => exact ⟨_, _, _, _, ha, fun x hx => by cases List.mem_singleton.1 hx; simp⟩
        | useCallback => show i.action.targets = []; rw [ha]; rfl
      · cases hc
    · cases hc
  · split at h
    · rename_i ha
      obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, _, _, _, ha, fun _ hx => hx⟩
    · rename_i ha
      split at h <;> cases h
      exact ⟨_, _, _, _, ha, nofun⟩
    · rename_i ha
      split at h <;> cases h
      exact ⟨_, _, _, _, ha, nofun⟩
    · cases h

/-! ## Which ones are left out -/

/-- A call that can be left out, with the array for it. -/
structure Call where
  /-- The variable that it writes. -/
  id : Nat
  /-- The variable with the object that it gives: its own one, or the function. -/
  value : Nat
  /-- The function that runs for it. That of `useCallback` doesn't. -/
  runs : Option Fn
  /-- What is in the array. -/
  dependencies : List Nat

/-- The variable that a value was read from, and the names on the way: `a.b`, and `a?.b`, which is what it reads or nothing. -/
def Found.origin (s : Found) : Nat → Nat → List Property → Nat × List Property
  | 0, x, path => (x, path)
  | n + 1, x, path => match s.from_[x]?.join with
    | some (.load y) => s.origin n y.id path
    | some (.op (.propertyLoad p) [y] ..) => s.origin n y.id (p :: path)
    | some _ => (x, path)
    | none => match (s.copies.getD x []).filter fun y => !(s.from_[y]?.join matches some (.op (.primitive _) ..)) with
      | [y] => if s.from_.contains y then s.origin n y path else (x, path)
      | _ => (x, path)

/-- Whether a value is only read: a variable, or a property of one. -/
def Found.isSimple (s : Found) (named : Nat → Bool) (n x : Nat) : Bool := let (y, _) := s.origin n x []; named y || s.from_[y]?.join matches some (.op (.primitive _) ..) | some (.op (.loadGlobal ..) ..)

/-- Those with a function and an array of simple expressions that are written out there. For the others nobody can see on what they depend. `named` says which variables are those of the source. -/
def calls (g : Graph.Function Op Ask) (named : Nat → Bool) : List Call :=
  let s := find g
  g.blocks.flatMap fun b => b.instrs.filterMap fun i => match called? s i with
    | some (h, f, [ds]) => match s.from_[f.id]?.join, s.from_[ds.id]?.join with
      | some (.op (.function fn _) ..), some (.op (.array items) xs _ []) =>
        if isPlain items && s.reads[ds.id]? == some 1 && s.reads[f.id]? == some 1 && xs.all (s.isSimple named g.size ·.id) then
          let (value, runs) := match h with
            | .useMemo => (i.lvalue.id, some fn)
            | .useCallback => (f.id, none)
          some { id := i.lvalue.id, value, runs, dependencies := xs.map (·.id) }
        else none
      | _, _ => none
    | _ => none

/-- Whether the value of a call is remembered as long as the array says: one of these blocks makes it, and depends on nothing but what is in the array, what is the same in every render, and what
such a block makes. Otherwise the call stays. -/
def Call.isKept (c : Call) (g : Graph.Function Op Ask) (isStable : Nat → Bool) (blocks : List (Scope Ask × List Nat)) : Bool :=
  let s := find g
  let origin (x : Nat) := s.origin g.size x []
  let wanted := c.dependencies.map origin
  let rec isMade : Nat → Nat → Bool
    | 0, _ => false
    | n + 1, x => blocks.any fun (b, writes) => writes.contains x && b.dependencies.all fun d =>
      let (x, path) := origin d.place.decl
      isStable x || wanted.any (fun (y, short) => x == y && short.isPrefixOf path) || isMade n x
  isMade (blocks.length + 1) c.value

/-- A mark after each call that was dropped. It says that nobody changes the value from here on. The copy before it is the value. -/
def marked (dropped : TreeSet Nat) (next : Nat) (g : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let (_, blocks) := g.blocks.foldl (init := (next, ([] : List (Graph.Block Op Ask)))) fun (n, out) b =>
    let (n, instrs) := b.instrs.foldl (init := (n, ([] : List (Instr Op)))) fun (n, is) i =>
      if dropped.contains i.lvalue.id then
        (n + 2, { lvalue := { id := n + 1, loc := i.loc }, action := .op (.finishMemoize i.lvalue.id) [], loc := i.loc } :: { lvalue := { id := n, loc := i.loc }, action := .load i.lvalue, loc := i.loc } :: i :: is)
      else (n, i :: is)
    (n, { b with instrs := instrs.reverse } :: out)
  Graph.Function.numberInstructions { g with blocks := blocks.reverse }

/-- Without the marks. They have done their work when it's clear which blocks there are. -/
partial def unmarked (ss : List (Tree.Stmt Op Ask)) : List (Tree.Stmt Op Ask) := ss.filterMap fun
  | .instr ⟨_, _, .action (.op (.startMemoize _) ..), _⟩ | .instr ⟨_, _, .action (.op (.finishMemoize _) ..), _⟩ => none
  | .instr i => some (.instr i)
  | .scope s body => some (.scope s (unmarked body))
  | .prunedScope s body => some (.prunedScope s (unmarked body))
  | .terminal t l n loc => some (.terminal (Id.run (Choose.inside (fun _ => pure ()) (fun _ => pure ()) (fun b => pure (unmarked b)) t)) l n loc)

end Forget

end ReactCompiler.Code
