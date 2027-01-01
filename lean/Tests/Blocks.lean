import ReactCompiler.Blocks.Propose
import ReactCompiler.Choose.All
import Tests.Passes
import Tests.Show

/-!
# How many blocks are remembered

spec 002 FR2. The functions of some modules go through all passes. This counts the versions that the check of a pass refuses, the blocks that come out, those that the check of the blocks lets
a function remember, and why it refuses others.
-/

namespace Tests.Blocks

open Facts.Syntax
open ReactCompiler ReactCompiler.Code ReactCompiler.Blocks ReactCompiler.Tree

/-! ## Why the check says no -/

section
variable (G : Guide) (p : Passed) (blocks : List Nat)

/-- What is known of a function that is called. -/
def called (a : Action Op) : String := match p.look a with
  | .call f _ | .callMethod _ f _ | .new f _ => match p.types.signature? (p.types.get f) with
    | some c =>
      let all := c.callee :: c.rest.toList ++ c.params
      if all.all fun e => e matches .read | .freeze then "a known function that only looks"
      else if all.all fun e => e matches .read | .freeze | .capture then "a known function that changes nothing and keeps its operands"
      else if c.changesOnlyForArgs then "a known function that changes something only when it gets a function that does"
      else "a known function that changes something"
    | none => "an unknown function"
  | _ => "an unknown function"

def note (b : Bool) (why : String) : List String := if b then [] else [why]

def actionWhy (here : Site) (a : Action Op) : List String :=
  let role := capturing p.role G
  let writes (r : List Nat) (x : Place) : List String := if writesOK G here r x.decl then [] else ["a block writes a variable that is written elsewhere, too"]
  match a with
  | .load _ => []
  | .store _ x _ | .declare _ x => writes (actionReach G role here a) x
  | .op _ args _ targets =>
    let r := reaches G args
    let where_ (r : List Nat) : String := if r.any (· == 0) then "is made in no scope" else if r.any fun b => blocks.contains b then "is made in a block" else "is made in another scope that was given up"
    targets.flatMap (writes (actionReach G role here a)) ++
      (if here.block then note (r.all fun b => b == here.region || b == 0 || b == 1 || !here.open_.contains b) "a block looks at an object that can change later" ++
        note (r.all fun b => !G.lent.contains b) "a block looks at what a hook lends" else []) ++
      match role a with
      | .stores => let r := (reaches G (args.take 1)).filter (!here.own.contains ·); note r.isEmpty s!"a change of an object that {where_ r}"
      | .calls => let r := r.filter (!here.own.contains ·); note r.isEmpty s!"a call of {called p a} with an object that {where_ r}"
      | .hook | .lends => note (!here.block) "a block calls a hook"
      | _ => []

mutual
partial def valueWhy (here : Site) : Value Op Ask → List String
  | .action a => actionWhy G p blocks here a
  | .logical _ l r => valueWhy here l ++ valueWhy here r
  | .conditional _ t y n => valueWhy here t ++ valueWhy here y ++ valueWhy here n
  | .sequence is v => is.flatMap (instrWhy here) ++ valueWhy here v
  | .optional _ _ o r => instrWhy here o ++ valueWhy here r
partial def instrWhy (here : Site) (i : Instr Op Ask) : List String :=
  valueWhy here i.value ++ match i.lvalue with
    | some x => note (writesOK G here (valueReach G (capturing p.role G) here i.value) x.decl) "a block writes a variable that is written elsewhere, too"
    | none => []
end

mutual
partial def stmtWhy (here : Site) (later reads : List Nat) : Stmt Op Ask → List String
  | .instr i => instrWhy G p blocks here i
  | .terminal t _ _ _ => terminalWhy here later reads t
  | .scope s body =>
    note (!here.block) "a block in another one" ++ note (!later.contains s.id) "two blocks with the same number" ++ note (s.dependencies.all (·.path.isEmpty)) "a path as a dependency" ++
      note (!s.dependencies.any fun d => (stmtsWrites body).contains d.place.decl) "a block reads or gives a variable that it writes, and that is written elsewhere, too" ++
      note ((stmtsWrites body).all fun x => !(scopeReads s ++ reads).contains x || (outputs s).contains x) "a block writes a variable that isn't in the cache" ++
      stmtsWhy { region := s.id, block := true, open_ := later } [] [] body
  | .prunedScope s body => if here.block then stmtsWhy here later reads body else stmtsWhy { region := s.id } (here.region :: later) reads body
partial def stmtsWhy (here : Site) (later reads : List Nat) : List (Stmt Op Ask) → List String
  | [] => []
  | s :: ss => stmtWhy here (here.region :: stmtsRegions ss ++ later) (stmtsReads ss ++ reads) s ++ stmtsWhy here later reads ss
partial def terminalWhy (here : Site) (later reads : List Nat) : Terminal Op Ask → List String
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cases => cases.flatMap fun c => stmtsWhy here later reads c.body
  | .doWhile b _ t | .while _ t b => valueWhy G p blocks here t ++ stmtsWhy here [] [] b
  | .for i _ t u b => valueWhy G p blocks here i ++ valueWhy G p blocks here t ++ (u.toList.flatMap (valueWhy G p blocks here)) ++ stmtsWhy here [] [] b
  | .forOf i _ t b => valueWhy G p blocks here i ++ valueWhy G p blocks here t ++ stmtsWhy here [] [] b
  | .forIn _ i b => valueWhy G p blocks here i ++ stmtsWhy here [] [] b
  | .if _ _ y n => stmtsWhy here later reads y ++ stmtsWhy here later reads (n.getD [])
  | .label b => stmtsWhy here later reads b
  | .try b _ h => stmtsWhy here (here.region :: stmtsRegions h ++ later) (stmtsReads h ++ reads) b ++ stmtsWhy here later reads h
end

end

/-- Why the check refuses a function with these blocks, or nothing. -/
def refusalOf (p : Passed) (t : Tree.Function Op Ask) : Option (List String) :=
  let (t, G) := complete p.role t
  if check p.role G t then none
  else
    let why := (note (!G.lent.any (blockIds t).contains) "a hook lends what a block makes" ++ stmtsWhy G p (blockIds t) {} [] [] t.body).eraseDups
    some (if !stmtsFlat t.body then ["a block in a loop or in another one"] else if why.isEmpty then ["something else"] else why)

/-- The same when only the blocks are remembered for which `q` holds. What is within a scope that was given up can belong to that one, or be for itself. -/
def refusal (p : Passed) (q : Nat → Bool) (t : Tree.Function Op Ask) : Option (List String) :=
  let with_ (alsoGiven : Bool) : Tree.Function Op Ask := { t with body := Choose.dissolve alsoGiven false (Choose.giveUp (fun s => !q s.id) t.body) }
  (refusalOf p (with_ true)).bind fun why => (refusalOf p (with_ false)).map fun _ => why

/-! ## Counting -/

structure Counts where
  functions : Nat := 0
  /-- Functions that a pass stopped. -/
  stopped : List String := []
  /-- Versions that aren't accepted, with the pass. -/
  refused : List String := []
  /-- Blocks that were chosen, and those that can be remembered. -/
  chosen : Nat := 0
  remembered : Nat := 0
  /-- Functions with blocks, those of which some are remembered, and those of which all are. -/
  withBlocks : Nat := 0
  some_ : Nat := 0
  all_ : Nat := 0
  /-- Why no block of a function can be remembered, whatever it is, with the function. -/
  alone : List (String × List String) := []
  /-- Why a block can't. -/
  why : List (String × List String) := []

def known : Known Passes.M where
  Const := Primitive
  value _ := ()
  undefined := .undefined
  gives := Op.gives?
  idle := Op.isIdle
  calm := Op.isIdle
  answer := Ask.known
  turns := Op.turn
  literal p := some (.primitive p)

/-- The first version that doesn't do the same as the one before. -/
def refusedIn : List (Version Op Ask) → Option String
  | .graph _ _ f :: .graph pass drops g :: rest => if Graph.agrees known drops f g then refusedIn (.graph pass drops g :: rest) else some pass
  | .graph _ _ f :: .tree pass t :: rest => if Tree.agreesWith known f t then refusedIn (.tree pass t :: rest) else some pass
  | .tree _ t :: .tree pass u :: rest => if Tree.agrees known t u then refusedIn (.tree pass u :: rest) else some pass
  | _ => none
termination_by vs => vs.length

def count (name : String) (kind : Graph.FunctionKind) (l : Lowered) (show_ : Bool) : StateT Counts IO Unit := do
  let fs := (l.functions.filter (·.1 == l.main) ++ l.functions.filter (·.1 != l.main)).map fun (n, f) => (n, (if n == l.main then { f with kind } else f).markPredecessors)
  modify fun c => { c with functions := c.functions + 1 }
  match passes {} (fun d => l.names.lookup d) { known := Family.constantPropagation known Passes.nested, idle := Op.isIdle, calm := Op.isIdle } fs with
  | .error e => modify fun c => { c with stopped := c.stopped ++ [s!"{name}: {e}"] }
  | .ok p =>
    for (_, vs) in p.versions do
      if let some pass := refusedIn vs then modify fun c => { c with refused := c.refused ++ [s!"{pass}: {name}"] }
    let some t := p.trees.lookup l.main | return
    let ids := (stmtsBlocks t.body).map (·.1.id)
    if ids.isEmpty then return
    modify fun c => { c with withBlocks := c.withBlocks + 1, chosen := c.chosen + ids.length }
    if show_ then IO.println (showTree (fun d => l.names.lookup d) (complete p.role { t with body := Choose.dissolve true false t.body }).1)
    match refusal p (fun _ => false) t with
    | some why =>
      modify fun c => { c with alone := c.alone ++ [(name, why)] }
      if show_ then IO.println s!"{name}: {ids.length} blocks, none: {why}"
    | none =>
      let mut good := []
      for b in ids do
        match refusal p (fun c => good.contains c || c == b) t with
        | none => good := b :: good
        | some why =>
          modify fun c => { c with why := c.why ++ [(name, why)] }
          if show_ then IO.println s!"{name}: block {b}: {why}"
      modify fun c => { c with remembered := c.remembered + good.length, some_ := c.some_ + (if good.isEmpty then 0 else 1), all_ := c.all_ + (if good.length == ids.length then 1 else 0) }

/-- How often each reason is there, how often it's the only one, and some of the functions. -/
def reasons (xs : List (String × List String)) : List String :=
  let all : List (String × Nat) := Fixtures.counted (xs.flatMap Prod.snd)
  all.map fun (why, n) =>
    let here := xs.filter (·.2.contains why)
    let single := here.filter (·.2.length = 1)
    let names := ((if single.isEmpty then here else single).take 3).map fun (name, _) => ((name.splitOn "/").getLast?).getD name
    s!"  {n} ({single.length} only for this)  {why}\n      {", ".intercalate names}"

def main (dir : String) (only : Option String := none) : IO UInt32 := do
  let mut counts : Counts := {}
  for f in ← Fixtures.files dir do
    if let some o := only then if !(f.fileName.getD "").startsWith o then continue
    let source ← IO.FS.readFile f
    let .ok m := Fixtures.read source | continue
    let outside := Entry.outside m
    let lowered (t : Top) : StateM (List (String × Graph.FunctionKind × Lowered)) Func := do
      if Entry.isWanted (Fixtures.mode source) outside t then
        if let .ok l := lower t.func t.isExpr outside then modify ((t.name.getD "", (Entry.kind outside t).getD .other, l) :: ·)
      return t.func
    for (name, kind, l) in ((eachTop lowered m).run []).2.reverse do
      counts := (← (count s!"{f}: {name}" kind l only.isSome).run counts).2
  let c := counts
  if only.isSome then for s in c.stopped ++ c.refused do IO.println s
  IO.println s!"{c.functions} functions, {c.stopped.length} stopped by a pass, {c.refused.length} versions refused"
  for (why, n) in Fixtures.counted (c.stopped.map fun s => ((s.splitOn ": ").drop 2).headD "") do IO.println s!"  {n}  stopped: {why}"
  for (why, n) in Fixtures.counted c.refused do IO.println s!"  {n}  refused: {why}"
  IO.println s!"{c.withBlocks} with {c.chosen} blocks. {c.remembered} blocks are remembered, in {c.some_} functions, and all blocks in {c.all_}"
  IO.println s!"{c.withBlocks - c.some_} functions without any, and why none can be, whatever the blocks are:"
  (reasons c.alone).forM (IO.println ·)
  IO.println "why a block can't be:"
  (reasons c.why).forM (IO.println ·)
  return 0

end Tests.Blocks
