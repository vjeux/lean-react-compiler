import ReactCompiler.Blocks.Check
import ReactCompiler.Flow.Order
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
  /-- The variable can have the objects in the value of one of these. -/
  | has (site : Site) (x : Nat) (from_ : List (Action Op))
  /-- The variable of a `catch` can have any. -/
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
  | .store _ x _ | .declare _ x => [.has site x.decl [a]]
  | .op _ _ _ targets => targets.map fun x => .has site x.decl [a]

mutual
def valueWants (site : Site) : Value Op Ask → List (Wants Op)
  | .action a => actionWants site a
  | .logical _ l r => valueWants site l ++ valueWants site r
  | .conditional _ t y n => valueWants site t ++ (valueWants site y ++ valueWants site n)
  | .sequence is v => instrsWants site is ++ valueWants site v
  | .optional _ _ o r => instrWants site o ++ valueWants site r
def instrWants (site : Site) : Instr Op Ask → List (Wants Op)
  | ⟨_, x, v, _⟩ => valueWants site v ++ match x with | some x => [.has site x.decl (valueEnds v)] | none => []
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
  | .try b x h => stmtsWants site b ++ ((match x with | some x => [.all x.decl, .has site x.decl []] | none => []) ++ stmtsWants site h)
def casesWants (site : Site) : List (Case Op Ask) → List (Wants Op)
  | [] => []
  | ⟨_, b⟩ :: cs => stmtsWants site b ++ casesWants site cs
end

/-! ## The smallest guide -/

structure Tables where
  has : Std.HashMap Nat (List Nat) := {}
  holds : Std.HashMap Nat (List Nat) := {}
  lent : List Nat := []
  /-- Something was added. -/
  more : Bool := false

def Tables.guide {Ask : Type} (t : Tables) : Guide Op Ask where
  has x := t.has.getD x []
  holds b := t.holds.getD b []
  home _ := none
  lent := t.lent

def addTo (old new : List Nat) : List Nat := new.foldl (fun bs b => if bs.contains b then bs else b :: bs) old

def Tables.addHas (t : Tables) (x : Nat) (bs : List Nat) : Tables :=
  let old := t.has.getD x []
  let new := addTo old bs
  if new.length == old.length then t else { t with has := t.has.insert x new, more := true }

def Tables.addHolds (t : Tables) (b : Nat) (bs : List Nat) : Tables :=
  let old := t.holds.getD b []
  let new := addTo old bs
  if new.length == old.length then t else { t with holds := t.holds.insert b new, more := true }

def Tables.addLent (t : Tables) (bs : List Nat) : Tables :=
  let new := addTo t.lent bs
  if new.length == t.lent.length then t else { t with lent := new, more := true }

/-- One of these things is said. -/
def Tables.say (role : Action Op → Role) (all : List Nat) (t : Tables) (w : Wants Op) : Tables :=
  let G (t : Tables) : Guide Op Unit := t.guide
  match w with
  | .has site x from_ => t.addHas x (from_.flatMap (actionHas (G t) (capturing role (G t)) site ·))
  | .all x => t.addHas x all
  | .runs site a => match a with
    | .op _ args _ _ =>
      -- what one gets to from something that one gets to
      let t := (hasAll (G t) args).foldl (fun t b => t.addHolds b (((G t).holds b).flatMap (G t).holds)) t
      let r := reaches (G t) args
      match capturing role (G t) a with
      | .makes | .captures | .finds | .stores => t.addHolds site.region (site.region :: r)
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
    | .has site x _ =>
      let b := if site.block && !params.contains x then some site.region else none
      match t[x]? with
      | none => t.insert x b
      | some b' => if b == b' then t else t.insert x none
    | _ => t) {}

/-- The smallest guide that agrees with each instruction of `f`. -/
def propose (role : Action Op → Role) (f : Function Op Ask) : Guide Op Ask :=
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

/-! ## What is so from some place on -/

/-- A number by which a statement is found again. Two different ones can have the same, and so can two values and two points. -/
def stmtMark : Stmt Op Ask → UInt64
  | .instr i => mixHash 1 (hash i.id)
  | .terminal _ _ n _ => mixHash 2 (hash n)
  | .scope s _ => mixHash 3 (hash s.id)
  | .prunedScope s _ => mixHash 4 (hash s.id)

def stmtsMark : List (Stmt Op Ask) → UInt64
  | [] => 5
  | s :: _ => stmtMark s

partial def valueMark : Value Op Ask → UInt64
  | .action a => mixHash 6 (hash ((a.reads ++ a.targets).map Place.decl))
  | .logical _ l r => mixHash 7 (mixHash (valueMark l) (valueMark r))
  | .conditional _ t y n => mixHash 8 (mixHash (valueMark t) (mixHash (valueMark y) (valueMark n)))
  | .sequence is v => is.foldl (fun h i => mixHash h (valueMark i.value)) (valueMark v)
  | .optional _ _ o r => mixHash 9 (mixHash (valueMark o.value) (valueMark r))

def frameMark : Frame Op Ask → UInt64
  | .stmts rest => mixHash 10 (stmtsMark rest)
  | .assign x rest => mixHash 11 (mixHash (hash (x.map Place.decl)) (stmtsMark rest))
  | .before x rest w => mixHash 12 (mixHash (hash (x.map Place.decl)) (mixHash (hash rest.length) (valueMark w)))
  | .logical _ r => mixHash 13 (valueMark r)
  | .conditional _ y n => mixHash 14 (mixHash (valueMark y) (valueMark n))
  | .optional _ x r => mixHash 15 (mixHash (hash (x.map Place.decl)) (valueMark r))
  | .init l => mixHash 16 (stmtsMark l.body)
  | .test l => mixHash 17 (stmtsMark l.body)
  | .update l => mixHash 18 (stmtsMark l.body)
  | .body l => mixHash 19 (stmtsMark l.body)
  | .scope s => mixHash 20 (hash s.id)
  | .try _ h => mixHash 21 (stmtsMark h)
  | .label _ => 22
  | .switch => 23

def pointMark (p : Point Op Ask) : UInt64 := p.around.foldl (fun h f => mixHash h (frameMark f)) <| match p.spot with
  | .stmts rest => mixHash 24 (stmtsMark rest)
  | .value v => mixHash 25 (valueMark v)
  | .given short => if short then 26 else 27

/-- The points of a function, with what is known there and how many ways come in. -/
structure Points (Op Ask : Type) where
  all : Array (Point Op Ask × List Fact × Nat) := #[]
  marks : Std.HashMap UInt64 (List Nat) := {}

/-- Where a point comes in the text: what runs next after it, and the inner ones first. So a place where ways come together waits for all of them. -/
def order (p : Point Op Ask) : Nat × Nat :=
  let first (ss : List (Stmt Op Ask)) : Option Nat := match ss with
    | .instr i :: _ => some i.id
    | .terminal _ _ n _ :: _ => some n
    | .scope s _ :: _ | .prunedScope s _ :: _ => some s.first
    | [] => none
  let here := match p.spot with
    | .stmts ss => first ss
    | _ => none
  let next := here <|> p.around.findSome? fun
    | .stmts ss | .assign _ ss => first ss
    | _ => none
  (next.getD 1000000000, 1000000000 - p.around.length)

section
variable [DecidableEq Op] [DecidableEq Ask] (role : Action Op → Role)

/-- Where it goes on, with what is known there. -/
def nexts (p : Point Op Ask) (fs : List Fact) : List (Point Op Ask × List Fact) :=
  let go (e : Chart.Edge (Point Op Ask)) := (e.to, moved e.moves fs)
  match p.act with
  | .stops | .returns _ | .throws _ => []
  | .goes e => [go e]
  | .asks _ _ yes no => [go yes, go no]
  | .picks _ _ arms otherwise => arms.map (go ·.2) ++ [go otherwise]
  | .runs _ args x xs after caught => (after, ran (p.role role) args x xs fs) :: caught.toList.map fun (y, e) => (e.to, moved e.moves (kept (p.role role) y.toList fs))

/-- Goes through the function until nothing changes any more. `keeps` says which facts are worth it. -/
partial def explore (keeps : Point Op Ask → Fact → Bool) (todo : Std.TreeMap ((Nat × Nat) × Nat) Unit (compareLex (compareOn fun x => x.1.1) (compareLex (compareOn fun x => x.1.2) (compareOn fun x => x.2))))
    (F : Points Op Ask) : Points Op Ask := match todo.minKey? with
  | none => F
  | some k => match F.all[k.2]? with
    | none => F
    | some (p, fs, _) =>
      let (todo, F) := (nexts role p fs).foldl (init := (todo.erase k, F)) fun (todo, F) (q, gs) =>
        let gs := (gs.filter (keeps q)).eraseDups
        let m := pointMark q
        let same := F.marks.getD m []
        match same.find? fun i => match F.all[i]? with | some (q', _) => decide (q = q') | none => false with
        | some i => match F.all[i]? with
          | some (_, old, n) =>
            let new := old.filter gs.contains
            (if new.length = old.length then todo else todo.insert (order q, i) (), { F with all := F.all.set! i (q, new, n + 1) })
          | none => (todo, F)
        | none => (todo.insert (order q, F.all.size) (), { all := F.all.push (q, gs, 1), marks := F.marks.insert m (F.all.size :: same) })
      explore keeps todo F

/-- All points of a function. Facts are worth it about variables that are read somewhere and have objects of this render. -/
def pointsOf (G : Guide Op Ask) (f : Function Op Ask) : Points Op Ask :=
  let start : Point Op Ask := ⟨.stmts f.body, []⟩
  let reads : Std.HashMap Nat Nat := (stmtsReads f.body).foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}
  let useful (q : Point Op Ask) (x : Nat) : Bool := match x with
    | 0 => !(q.spot matches .stmts _)
    | x + 1 => 0 < reads.getD x 0 && !(G.has x).isEmpty
  let keeps (q : Point Op Ask) : Fact → Bool
    | .given x => useful q x
    | .same x y | .inside x y => useful q x && useful q y
  explore role keeps (Std.TreeMap.empty.insert (order start, 0) ()) { all := #[(start, [], 1)], marks := ({} : Std.HashMap UInt64 (List Nat)).insert (pointMark start) [0] }

end

/-- For each instruction, by the variable that gets its value and those that it reads: which of these React has got before, wherever it stands. -/
abbrev Givens := Std.HashMap (Nat × List Nat) (List Nat)

def givenKey (to : Option Place) (a : Action Op) : Nat × List Nat := ((to.map fun x => x.decl + 1).getD 0, a.reads.map Place.decl)

def Points.givens (F : Points Op Ask) : Givens := F.all.foldl (init := {}) fun m (p, fs, _) => match p with
  | ⟨.value (.action a), around⟩ =>
    let to := match around with
      | .assign x _ :: _ | .before x _ _ :: _ | .optional _ x _ :: _ => x
      | _ => none
    let k := givenKey to a
    let now := (a.reads.map Place.decl).filter fun x => fs.contains (.given (x + 1))
    m.insert k (match m[k]? with | some old => old.filter now.contains | none => now)
  | _ => m

section
variable (G : Guide Op Ask) (m : Givens)

mutual
partial def flagValue (to : Option Place) : Value Op Ask → Value Op Ask
  | .action a =>
    let given := m.getD (givenKey to a) []
    .action (a.mapReads fun x => { x with given := given.contains x.decl && !(G.has x.decl).isEmpty })
  | .logical q l r => .logical q (flagValue none l) (flagValue to r)
  | .conditional q t y n => .conditional q (flagValue none t) (flagValue to y) (flagValue to n)
  | .sequence is v => .sequence (is.map flagInstr) (flagValue to v)
  | .optional b q o r => .optional b q (flagInstr o) (flagValue to r)
partial def flagInstr (i : Instr Op Ask) : Instr Op Ask := { i with value := flagValue i.lvalue i.value }
end

mutual
partial def flagStmt : Stmt Op Ask → Stmt Op Ask
  | .instr i => .instr (flagInstr G m i)
  | .scope s b => .scope s (b.map flagStmt)
  | .prunedScope s b => .prunedScope s (b.map flagStmt)
  | .terminal t l n c => .terminal (flagTerminal t) l n c
partial def flagTerminal : Terminal Op Ask → Terminal Op Ask
  | .switch q x cases => .switch q x (cases.map fun c => { c with body := c.body.map flagStmt })
  | .doWhile b q t => .doWhile (b.map flagStmt) q (flagValue G m none t)
  | .while q t b => .while q (flagValue G m none t) (b.map flagStmt)
  | .for i q t u b => .for (flagValue G m none i) q (flagValue G m none t) (u.map (flagValue G m none)) (b.map flagStmt)
  | .forOf i q t b => .forOf (flagValue G m none i) q (flagValue G m none t) (b.map flagStmt)
  | .forIn q i b => .forIn q (flagValue G m none i) (b.map flagStmt)
  | .if q x y n => .if q x (y.map flagStmt) (n.map (·.map flagStmt))
  | .label b => .label (b.map flagStmt)
  | .try b x h => .try (b.map flagStmt) x (h.map flagStmt)
  | t => t
end

end

/-- The table for the check has the points where ways come together, and some others, so that the facts are only those that are worth it. -/
def Points.table (F : Points Op Ask) : Table Op Ask :=
  let isEntry : Nat × Point Op Ask × List Fact × Nat → Bool | (i, p, _, n) => 1 < n || p.spot matches .stmts _ && i % 8 = 0
  let chosen := (F.all.toList.zipIdx.map fun (x, i) => (i, x)).filter isEntry
  let places : Std.HashMap UInt64 (List Nat) := chosen.zipIdx.foldl (fun m ((_, p, _), i) => let k := pointMark p; m.insert k (i :: m.getD k [])) {}
  { entries := (chosen.map fun (_, p, fs, _) => (p, fs)).toArray, find := fun p => places.getD (pointMark p) [], fuel := F.all.size + 1 }

section
variable [DecidableEq Op] [DecidableEq Ask] (role : Action Op → Role) (f : Function Op Ask)

/-- The same function, where each read says whether React has got the objects by then, and the guide for it. -/
def withMarks : Function Op Ask × Guide Op Ask :=
  let G₀ := propose role f
  let f := { f with body := f.body.map (flagStmt G₀ (pointsOf role G₀ f).givens) }
  -- for the new guide the marked reads have no objects, so the first one says what is worth it
  (f, { propose role f with known := (pointsOf role G₀ f).table })

/-- The same function, where each block says all that it depends on and all that it gives, and has these marks, and the guide for it. Blocks in loops and in others have to be given up before. -/
def complete : Function Op Ask × Guide Op Ask := withMarks role { f with body := completeStmts (propose role f).home [] f.body }

end

end ReactCompiler.Blocks
