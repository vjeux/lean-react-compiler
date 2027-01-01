import ReactCompiler.Blocks.Check
import Std.Data.HashMap

/-!
# A guide for the check

`propose` makes the guide that `check` wants, from the function alone: the smallest one that agrees with every instruction. So a pass that chooses the blocks doesn't have to bring one.
`complete` writes down for each block what it depends on and what it gives, as the check wants it. Nothing here is trusted, and nothing is proved of it: where it's wrong, the check says no.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {Op Ask : Type}

/-! ## What the instructions ask of a guide -/

/-- One thing that a guide has to say. -/
inductive Wants (Op : Type) where
  /-- From the variable one reaches what one reaches from the value of one of these. -/
  | reach (site : Site) (x : Nat) (from_ : List (Action Op))
  /-- From the variable of a `catch` one can reach everything. -/
  | all (x : Nat)
  /-- This instruction runs here. -/
  | runs (site : Site) (a : Action Op)

mutual
/-- The instructions whose value this value can be. -/
def valueEnds : Value Op Ask → List (Action Op)
  | .action a => [a]
  | .logical _ l r => valueEnds l ++ valueEnds r
  | .conditional _ _ y n => valueEnds y ++ valueEnds n
  | .sequence _ v => valueEnds v
  | .optional _ _ o r => instrEnds o ++ valueEnds r
def instrEnds : Instr Op Ask → List (Action Op)
  | ⟨_, _, v, _⟩ => valueEnds v
end

def actionWants (site : Site) (a : Action Op) : List (Wants Op) := .runs site a :: match a with
  | .load _ => []
  | .store _ x _ | .declare _ x => [.reach site x.decl [a]]
  | .op _ _ _ targets => targets.map fun x => .reach site x.decl [a]

mutual
def valueWants (site : Site) : Value Op Ask → List (Wants Op)
  | .action a => actionWants site a
  | .logical _ l r => valueWants site l ++ valueWants site r
  | .conditional _ t y n => valueWants site t ++ (valueWants site y ++ valueWants site n)
  | .sequence is v => instrsWants site is ++ valueWants site v
  | .optional _ _ o r => instrWants site o ++ valueWants site r
def instrWants (site : Site) : Instr Op Ask → List (Wants Op)
  | ⟨_, x, v, _⟩ => valueWants site v ++ match x with | some x => [.reach site x.decl (valueEnds v)] | none => []
def instrsWants (site : Site) : List (Instr Op Ask) → List (Wants Op)
  | [] => []
  | i :: is => instrWants site i ++ instrsWants site is
end

mutual
def stmtWants (site : Site) : Stmt Op Ask → List (Wants Op)
  | .instr i => instrWants site i
  | .terminal t _ _ _ => terminalWants site t
  | .scope s body => stmtsWants { region := s.id, block := true } body
  | .prunedScope s body => if site.block then stmtsWants site body else stmtsWants { region := s.id } body
def stmtsWants (site : Site) : List (Stmt Op Ask) → List (Wants Op)
  | [] => []
  | s :: ss => stmtWants site s ++ stmtsWants site ss
def terminalWants (site : Site) : Terminal Op Ask → List (Wants Op)
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cases => casesWants site cases
  | .doWhile b _ t | .while _ t b => valueWants site t ++ stmtsWants site b
  | .for i _ t u b => valueWants site i ++ (valueWants site t ++ ((match u with | some u => valueWants site u | none => []) ++ stmtsWants site b))
  | .forOf i _ t b => valueWants site i ++ (valueWants site t ++ stmtsWants site b)
  | .forIn _ i b => valueWants site i ++ stmtsWants site b
  | .if _ _ y n => stmtsWants site y ++ match n with | some n => stmtsWants site n | none => []
  | .label b => stmtsWants site b
  | .try b x h => stmtsWants site b ++ ((match x with | some x => [.all x.decl, .reach site x.decl []] | none => []) ++ stmtsWants site h)
def casesWants (site : Site) : List (Case Op Ask) → List (Wants Op)
  | [] => []
  | ⟨_, b⟩ :: cs => stmtsWants site b ++ casesWants site cs
end

/-! ## The smallest guide -/

structure Tables where
  reach : Std.HashMap Nat (List Nat) := {}
  holds : Std.HashMap Nat (List Nat) := {}
  lent : List Nat := []
  /-- Something was added. -/
  more : Bool := false

def Tables.guide (t : Tables) : Guide where
  reach x := t.reach.getD x []
  holds b := t.holds.getD b []
  home _ := none
  lent := t.lent

def addTo (old new : List Nat) : List Nat := new.foldl (fun bs b => if bs.contains b then bs else b :: bs) old

def Tables.addReach (t : Tables) (x : Nat) (bs : List Nat) : Tables :=
  let old := t.reach.getD x []
  let new := addTo old bs
  if new.length == old.length then t else { t with reach := t.reach.insert x new, more := true }

def Tables.addHolds (t : Tables) (b : Nat) (bs : List Nat) : Tables :=
  let old := t.holds.getD b []
  let new := addTo old bs
  if new.length == old.length then t else { t with holds := t.holds.insert b new, more := true }

def Tables.addLent (t : Tables) (bs : List Nat) : Tables :=
  let new := addTo t.lent bs
  if new.length == t.lent.length then t else { t with lent := new, more := true }

/-- One of these things is said. -/
def Tables.say (role : Action Op → Role) (all : List Nat) (t : Tables) : Wants Op → Tables
  | .reach site x from_ => t.addReach x (from_.flatMap (actionReach t.guide (capturing role t.guide) site ·))
  | .all x => t.addReach x all
  | .runs site a => match a with
    | .op _ args _ _ =>
      -- what one reaches from something that one reaches
      let t := args.foldl (fun t x => t.addReach x.decl ((t.guide.reach x.decl).flatMap t.guide.holds)) t
      let r := reaches t.guide args
      match capturing role t.guide a with
      | .makes | .stores => t.addHolds site.region (site.region :: r)
      | .calls => t.addHolds site.region [site.region]
      | .lends => t.addLent r
      | _ => t
    | _ => t

def Tables.sayAll (role : Action Op → Role) (all : List Nat) (wants : List (Wants Op)) : Nat → Tables → Tables
  | 0, t => t
  | n + 1, t =>
    let t := wants.foldl (Tables.say role all) { t with more := false }
    if t.more then sayAll role all wants n t else t

/-- The block that alone writes a variable. -/
def homes (params : List Nat) (wants : List (Wants Op)) : Std.HashMap Nat (Option Nat) :=
  wants.foldl (fun t w => match w with
    | .reach site x _ =>
      let b := if site.block && !params.contains x then some site.region else none
      match t[x]? with
      | none => t.insert x b
      | some b' => if b == b' then t else t.insert x none
    | _ => t) {}

/-- The smallest guide that agrees with each instruction of `f`. -/
def propose (role : Action Op → Role) (f : Function Op Ask) : Guide :=
  let wants := stmtsWants {} f.body
  let all := regionIds f
  let home := homes ((f.context ++ f.params.map (·.place)).map Place.decl) wants
  let t := Tables.sayAll role all wants (wants.length * (all.length + 1) + 1) { holds := ({} : Std.HashMap Nat (List Nat)).insert 1 all.eraseDups }
  { t.guide with home := fun x => (home[x]?).join }

/-! ## What a block depends on, and what it gives -/

section
variable (home : Nat → Option Nat)

mutual
/-- `reads` are the variables that are read after it. -/
def completeStmt (reads : List Nat) : Stmt Op Ask → Stmt Op Ask
  | .instr i => .instr i
  | .terminal t l i c => .terminal (completeTerminal reads t) l i c
  | .scope s body =>
    let writes := stmtsWrites body
    let early := match s.earlyReturn with | some r => [r.test.decl, r.value.decl] | none => []
    let gives := ((s.declarations.map (·.1.decl) ++ s.reassignments.map Place.decl) ++ writes.filter fun x => (early ++ reads).contains x).eraseDups.filter writes.contains
    let declared := s.declarations.filter fun d => writes.contains d.1.decl
    let other := gives.filter fun x => !declared.any fun d => d.1.decl == x
    let needs := ((stmtsReads body ++ gives ++ early).filter fun x => home x != some s.id).eraseDups
    let old := s.dependencies.filter fun d => d.path.isEmpty && !writes.contains d.place.decl
    let more := needs.filter fun x => !old.any fun d => d.place.decl == x
    .scope { s with dependencies := old ++ more.map (fun x => { place := { id := x } }), declarations := declared, reassignments := other.map fun x => { id := x } } body
  | .prunedScope s body => .prunedScope s (completeStmts reads body)
def completeStmts (reads : List Nat) : List (Stmt Op Ask) → List (Stmt Op Ask)
  | [] => []
  | s :: ss => completeStmt (stmtsReads ss ++ reads) s :: completeStmts reads ss
def completeTerminal (reads : List Nat) : Terminal Op Ask → Terminal Op Ask
  | .switch a x cases => .switch a x (completeCases reads cases)
  | .if a x y n => .if a x (completeStmts reads y) (match n with | some n => some (completeStmts reads n) | none => none)
  | .label b => .label (completeStmts reads b)
  | .try b x h => .try (completeStmts (stmtsReads h ++ reads) b) x (completeStmts reads h)
  | t => t
def completeCases (reads : List Nat) : List (Case Op Ask) → List (Case Op Ask)
  | [] => []
  | ⟨t, b⟩ :: cs => ⟨t, completeStmts (casesReads cs ++ reads) b⟩ :: completeCases reads cs
end

end

/-- The same function, where each block says all that it depends on and all that it gives, and the guide for it. Blocks in loops and in others have to be given up before. -/
def complete (role : Action Op → Role) (f : Function Op Ask) : Function Op Ask × Guide :=
  let G := propose role f
  ({ f with body := completeStmts G.home [] f.body }, G)

end ReactCompiler.Blocks
