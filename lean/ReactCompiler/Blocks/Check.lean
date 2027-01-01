import ReactCompiler.Blocks.Remember
import ReactCompiler.Blocks.Parts
import ReactCompiler.Blocks.Since
import ReactCompiler.Rules

/-!
# The check of the blocks

`check` decides of a function with its blocks whether they can be skipped. It trusts nobody who chose them. What they know of the variables comes along as a `Guide`, and the check goes
through the code and sees that each instruction agrees with it.

A **region** is a piece of the function in which objects are made and changed: a block, or one that was given up. It has the number of its scope, and 0 stands for the instructions that are
in none. What the check has to find out is that nobody changes an object after its region. Then a block that looks at objects of earlier regions sees what will always be there. Number 1 is
for objects of which nothing is known, but that nobody will change: what somebody made on the way, and what was thrown.

- For each variable the guide says of which regions the objects in its value can be (`has`), and for each region of which ones all those are that one gets to from its objects (`holds`).
  What is in neither of these, but reached, is no object that this render made and can change: it was there before, it came from a hook, or it was given to React.
- An instruction that may change what it reaches must reach objects of its own region only. Whoever looks at an object of this render is one of these, since a getter can run there.
- A read can say that React has got the objects in the variable by now (`Place.given`). Then it has none that somebody can change. `saysRight` sees that it's so, with a table that comes along.
- A block reads its dependencies, and variables that are written nowhere else (`home`). What it writes and somebody reads later is in the cache.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {Op Ask : Type}

/-- What is known of the variables of a function, by their numbers. -/
structure Guide (Op Ask : Type) where
  has : Nat → List Nat
  holds : Nat → List Nat
  /-- The block that a variable belongs to, if no other code writes it. -/
  home : Nat → Option Nat
  /-- The regions of objects that go to a hook that keeps them for anybody to change. No block looks at them. -/
  lent : List Nat := []
  /-- What is so from some place on. -/
  known : Table Op Ask := {}

/-- Where an instruction stands. -/
structure Site where
  region : Nat := 0
  /-- In a block that is remembered. -/
  block : Bool := false
  /-- In a block: the regions that are not over when it begins. -/
  open_ : List Nat := []

/-! ## The regions of some code -/

mutual
def stmtRegions : Stmt Op Ask → List Nat
  | .instr _ => []
  | .terminal t _ _ _ => terminalRegions t
  | .scope s body | .prunedScope s body => s.id :: stmtsRegions body
def stmtsRegions : List (Stmt Op Ask) → List Nat
  | [] => []
  | s :: ss => stmtRegions s ++ stmtsRegions ss
def terminalRegions : Terminal Op Ask → List Nat
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cases => casesRegions cases
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => stmtsRegions b
  | .if _ _ y n => stmtsRegions y ++ match n with | some n => stmtsRegions n | none => []
  | .try b _ h => stmtsRegions b ++ stmtsRegions h
def casesRegions : List (Case Op Ask) → List Nat
  | [] => []
  | ⟨_, b⟩ :: cs => stmtsRegions b ++ casesRegions cs
end

/-! ## Instructions -/

def within (xs ys : List Nat) : Bool := xs.all (ys.contains ·)

section
variable (G : Guide Op Ask) (role : Action Op → Role) (here : Site)

/-- The regions of the objects in a variable where it's read. -/
def hasIn (x : Place) : List Nat := if x.given then [] else G.has x.decl

/-- The regions of the objects in the values of some variables. -/
def hasAll (xs : List Place) : List Nat := xs.flatMap (hasIn G)

/-- The regions of all objects that one reaches from some variables. -/
def reaches (xs : List Place) : List Nat := hasAll G xs ++ (hasAll G xs).flatMap G.holds

/-- The region whose objects an instruction can change, if it's in one: those of regions 0 and 1 are never changed after the instruction that made them. -/
def Site.own : List Nat := if Nat.ble here.region 1 then [] else [here.region]

/-- The regions of the objects in the value of an instruction. -/
def actionHas (a : Action Op) : List Nat := match a with
  | .load x => hasIn G x
  | .store _ _ y => hasIn G y
  | .declare _ _ => []
  | .op _ args _ _ => match role a with
    | .makes | .captures => here.region :: reaches G args
    | .calls => [here.region]
    | .reads | .computes | .converts | .tells | .closes | .shows | .hook | .lends => []

/-- Here this variable can be written, with a value that has objects of these regions. -/
def writesOK (r : List Nat) (x : Nat) : Bool := within r (G.has x) && (match G.home x with | none => true | some b => here.block && b == here.region)

def actionOK (a : Action Op) : Bool := match a with
  | .load _ => true
  | .store _ x _ | .declare _ x => writesOK G here (actionHas G role here a) x.decl
  | .op _ args _ targets =>
    let r := reaches G args
    targets.all (writesOK G here (actionHas G role here a) ·.decl) &&
    -- what one reaches from something that one reaches
    r.all (fun b => within (G.holds b) r) &&
    (!here.block || r.all fun b => (b == here.region || b == 0 || b == 1 || !here.open_.contains b) && !G.lent.contains b) &&
    match role a with
    | .shows | .tells => true
    | .reads | .computes | .closes => r.isEmpty
    | .makes | .captures => within (here.region :: r) (G.holds here.region)
    | .calls | .converts => within r here.own && within [here.region] (G.holds here.region)
    | .hook => !here.block
    | .lends => !here.block && within r G.lent

mutual
def valueHas : Value Op Ask → List Nat
  | .action a => actionHas G role here a
  | .logical _ l r => valueHas l ++ valueHas r
  | .conditional _ _ y n => valueHas y ++ valueHas n
  | .sequence _ v => valueHas v
  | .optional _ _ o r => instrHas o ++ valueHas r
def instrHas : Instr Op Ask → List Nat
  | ⟨_, _, v, _⟩ => valueHas v
end

def lvalueOK (r : List Nat) : Option Place → Bool
  | some x => writesOK G here r x.decl
  | none => true

mutual
def valueOK : Value Op Ask → Bool
  | .action a => actionOK G role here a
  | .logical _ l r => valueOK l && valueOK r
  | .conditional _ t y n => valueOK t && (valueOK y && valueOK n)
  | .sequence is v => instrsOK is && valueOK v
  | .optional _ _ o r => instrOK o && valueOK r
def instrOK : Instr Op Ask → Bool
  | ⟨_, x, v, _⟩ => valueOK v && lvalueOK G here (valueHas G role here v) x
def instrsOK : List (Instr Op Ask) → Bool
  | [] => true
  | i :: is => instrOK i && instrsOK is
end

end

/-! ## Statements -/

section
variable (G : Guide Op Ask) (role : Action Op → Role) (blocks all : List Nat)

/-- What a block needs beside its instructions, when `reads` are the variables that are read after it. -/
def scopeOK (reads : List Nat) (s : Scope Ask) (body : List (Stmt Op Ask)) : Bool :=
  Nat.blt 1 s.id && blocks.contains s.id && all.contains s.id && (stmtsWrites body).all (fun x => !(scopeReads s ++ reads).contains x || (outputs s).contains x) &&
  s.dependencies.all (fun d => d.path.isEmpty && !(stmtsWrites body).contains d.place.decl) &&
  (stmtsReads body ++ scopeReads s).all fun x => (s.dependencies.map (·.place.decl)).contains x || G.home x == some s.id

mutual
/-- `later` are the regions that are not over after this code, and `reads` the variables that are read after it. -/
def stmtOK (here : Site) (later reads : List Nat) : Stmt Op Ask → Bool
  | .instr i => instrOK G role here i
  | .terminal t _ _ _ => terminalOK here later reads t
  | .scope s body => !here.block && (!later.contains s.id && within (stmtsRegions body) [s.id]) && scopeOK G blocks all reads s body && stmtsOK { region := s.id, block := true, open_ := later } [] [] body
  | .prunedScope s body => if here.block then stmtsOK here later reads body else Nat.blt 1 s.id && !blocks.contains s.id && all.contains s.id && stmtsOK { region := s.id } (here.region :: later) reads body
def stmtsOK (here : Site) (later reads : List Nat) : List (Stmt Op Ask) → Bool
  | [] => true
  | s :: ss => stmtOK here (here.region :: stmtsRegions ss ++ later) (stmtsReads ss ++ reads) s && stmtsOK here later reads ss
/-- No block is in a loop, so what comes after makes no difference there. -/
def terminalOK (here : Site) (later reads : List Nat) : Terminal Op Ask → Bool
  | .break _ _ | .continue _ _ | .return _ => true
  | .throw x => within (G.has x.decl) all
  | .switch _ _ cases => casesOK here later reads cases
  | .doWhile b _ t | .while _ t b => valueOK G role here t && stmtsOK here [] [] b
  | .for i _ t u b => valueOK G role here i && valueOK G role here t && (match u with | some u => valueOK G role here u | none => true) && stmtsOK here [] [] b
  | .forOf i _ t b => valueOK G role here i && valueOK G role here t && stmtsOK here [] [] b
  | .forIn _ i b => valueOK G role here i && stmtsOK here [] [] b
  | .if _ _ y n => stmtsOK here later reads y && match n with | some n => stmtsOK here later reads n | none => true
  | .label b => stmtsOK here later reads b
  | .try b x h => stmtsOK here (here.region :: stmtsRegions h ++ later) (stmtsReads h ++ reads) b && lvalueOK G here all x && stmtsOK here later reads h
def casesOK (here : Site) (later reads : List Nat) : List (Case Op Ask) → Bool
  | [] => true
  | ⟨_, b⟩ :: cs => stmtsOK here (here.region :: casesRegions cs ++ later) (casesReads cs ++ reads) b && casesOK here later reads cs
end

end

/-! ## Functions -/

def blockIds (f : Function Op Ask) : List Nat := (stmtsBlocks f.body).map (·.1.id)
def regionIds (f : Function Op Ask) : List Nat := 0 :: 1 :: stmtsRegions f.body

/-- The guide agrees with the function, when `role` says what its instructions are. -/
def agrees (role : Action Op → Role) (G : Guide Op Ask) (f : Function Op Ask) : Bool :=
  stmtsFlat f.body && decide (blockIds f).Nodup && (blockIds f).all (Nat.blt 1 ·) && (f.context ++ f.params.map (·.place)).all (fun x => (G.home x.decl).isNone) && within (regionIds f) (G.holds 1) &&
    G.lent.all (fun b => !(blockIds f).contains b && !(b == 1)) && stmtsOK G role (blockIds f) (regionIds f) {} [] [] f.body

/-- What an instruction is when it gets an object of this render. A function that captures none is one that nobody changes, and any other one is an object that has in it what it captures, as
`{ a }` has. Whoever looks at such an object, or makes a number of it, can run code that changes it. -/
def roleHere (role : Action Op → Role) (G : Guide Op Ask) (a : Action Op) : Role := match a with
  | .op _ args _ _ => if (reaches G args).isEmpty then role a else match role a with
    | .closes => .captures
    | .reads => .calls
    | .computes => .converts
    | r => r
  | _ => role a

/-- spec 002 FR2: all blocks of this function can be skipped (`check_sound`), when the rules are kept for what `role` says of its instructions. -/
def check [DecidableEq Op] [DecidableEq Ask] (role : Action Op → Role) (G : Guide Op Ask) (f : Function Op Ask) : Bool :=
  agrees (roleHere role G) G f && saysRight (roleHere role G) G.known f

/-- What the check has found out. -/
structure Passes (role : Action Op → Role) (G : Guide Op Ask) (f : Function Op Ask) : Prop where
  agrees : agrees role G f = true
  known : ∃ S, Follows role f S

theorem check_passes [DecidableEq Op] [DecidableEq Ask] {role : Action Op → Role} {G : Guide Op Ask} {f : Function Op Ask} (h : check role G f = true) : Passes (roleHere role G) G f := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨h.1, _, saysRight_follows h.2⟩

end ReactCompiler.Blocks
