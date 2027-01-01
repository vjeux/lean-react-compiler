import ReactCompiler.Flow.Checked

/-!
# What the search has to know of trees

Where ways come together in a tree, and which variables it has. As everything that only the search uses, nobody has to trust it.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)

namespace Tree

section
variable {Op Ask : Type}

/-! ## Going through all of a tree -/

mutual

/-- All variables in it. -/
def Value.places : Value Op Ask → List Place
  | .action a => a.reads ++ a.targets
  | .logical _ l r => l.places ++ r.places
  | .conditional _ t y n => t.places ++ y.places ++ n.places
  | .sequence is v => Instr.allPlaces is ++ v.places
  | .optional _ _ i r => i.places ++ r.places

def Instr.places : Instr Op Ask → List Place
  | ⟨_, x, v, _⟩ => x.toList ++ v.places

def Instr.allPlaces : List (Instr Op Ask) → List Place
  | [] => []
  | i :: is => i.places ++ Instr.allPlaces is

end

mutual

def Stmt.places : Stmt Op Ask → List Place
  | .instr i => i.places
  | .terminal t _ _ _ => t.places
  | .scope s body => (match s.earlyReturn with
      | some r => [r.test, r.value]
      | none => []) ++ Stmt.allPlaces body
  | .prunedScope _ body => Stmt.allPlaces body

def Stmt.allPlaces : List (Stmt Op Ask) → List Place
  | [] => []
  | s :: ss => s.places ++ Stmt.allPlaces ss

def Terminal.places : Terminal Op Ask → List Place
  | .break _ _ | .continue _ _ => []
  | .return x | .throw x => [x]
  | .switch _ x cs => x :: Case.allPlaces cs
  | .doWhile b _ t | .while _ t b => t.places ++ Stmt.allPlaces b
  | .for i _ t u b => i.places ++ t.places ++ (match u with
      | some u => u.places
      | none => []) ++ Stmt.allPlaces b
  | .forOf i _ t b => i.places ++ t.places ++ Stmt.allPlaces b
  | .forIn _ i b => i.places ++ Stmt.allPlaces b
  | .if _ x y n => x :: Stmt.allPlaces y ++ Stmt.somePlaces n
  | .label b => Stmt.allPlaces b
  | .try b x h => x.toList ++ Stmt.allPlaces b ++ Stmt.allPlaces h

def Stmt.somePlaces : Option (List (Stmt Op Ask)) → List Place
  | some b => Stmt.allPlaces b
  | none => []

def Case.allPlaces : List (Case Op Ask) → List Place
  | [] => []
  | ⟨x, b⟩ :: cs => x.toList ++ Stmt.allPlaces b ++ Case.allPlaces cs

end

/-- A number for a statement. An instruction or a terminal has the same one as no other. -/
def Stmt.number : Stmt Op Ask → Nat
  | .instr i => 2 * i.id
  | .terminal _ _ id _ => 2 * id
  | .scope s _ | .prunedScope s _ => 2 * s.id + 1

/-- Whether a run can take different ways in it. -/
def Value.branches : Value Op Ask → Bool
  | .action _ => false
  | _ => true

def Stmt.branches : Stmt Op Ask → Bool
  | .instr i => i.value.branches
  | _ => true

mutual

/-- The statements that come after one in which a run can take different ways, and some of the others. `n` counts those since the last one. -/
def Stmt.joins : Stmt Op Ask → TreeSet Nat → TreeSet Nat
  | .instr _, s => s
  | .terminal t _ _ _, s => t.joins s
  | .scope _ body, s | .prunedScope _ body, s => Stmt.allJoins body 0 s

def Stmt.allJoins : List (Stmt Op Ask) → Nat → TreeSet Nat → TreeSet Nat
  | [], _, s => s
  | a :: rest, n, s =>
    let s := a.joins s
    match rest with
    | b :: _ => if a.branches || n == 20 then Stmt.allJoins rest 0 (s.insert b.number) else Stmt.allJoins rest (n + 1) s
    | [] => s

def Terminal.joins : Terminal Op Ask → TreeSet Nat → TreeSet Nat
  | .break _ _, s | .continue _ _, s | .return _, s | .throw _, s => s
  | .switch _ _ cs, s => Case.allJoins cs s
  | .doWhile b _ _, s | .while _ _ b, s | .for _ _ _ _ b, s | .forOf _ _ _ b, s | .forIn _ _ b, s | .label b, s => Stmt.allJoins b 0 s
  | .if _ _ y n, s => Stmt.someJoins n (Stmt.allJoins y 0 s)
  | .try b _ h, s => Stmt.allJoins h 0 (Stmt.allJoins b 0 s)

def Stmt.someJoins : Option (List (Stmt Op Ask)) → TreeSet Nat → TreeSet Nat
  | some b, s => Stmt.allJoins b 0 s
  | none, s => s

/-- A case can also come after the one before it. -/
def Case.allJoins : List (Case Op Ask) → TreeSet Nat → TreeSet Nat
  | [], s => s
  | ⟨_, b⟩ :: cs, s => Case.allJoins cs (Stmt.allJoins b 0 (match b with
      | a :: _ => s.insert a.number
      | [] => s))

end

/-! ## Hints -/

/-- A point at which ways can come together. -/
def Point.joins (joins : TreeSet Nat) : Point Op Ask → Bool
  | ⟨.stmts (s :: _), _⟩ => joins.contains s.number
  | ⟨.stmts [], []⟩ => true
  | ⟨.value (.sequence _ _), _⟩ | ⟨.value _, .test _ :: _⟩ | ⟨.value _, .update _ :: _⟩ => true
  | ⟨.given _, .logical _ _ :: _⟩ | ⟨.given _, .conditional _ _ _ :: _⟩ | ⟨.given _, .optional _ _ _ :: _⟩ | ⟨.given _, .test _ :: _⟩ => true
  | _ => false

def Point.number : Point Op Ask → Nat
  | ⟨.stmts [], around⟩ => 64 * around.length
  | ⟨.stmts (s :: _), around⟩ => 64 * around.length + 4 * s.number + 1
  | ⟨.value (.sequence (i :: _) _), around⟩ => 64 * around.length + 4 * i.id + 2
  | ⟨.value _, around⟩ => 64 * around.length + 2
  | ⟨.given _, around⟩ => 64 * around.length + 3

/-- All variables of a function, by their numbers in the chart. -/
def Function.keys (f : Function Op Ask) : TreeSet Nat := TreeSet.ofList ((f.context ++ f.params.map (·.place) ++ Stmt.allPlaces f.body).map key)

end

end Tree

namespace Graph

variable {Op Ask : Type}

/-- All places in a graph. -/
def Function.places (f : Function Op Ask) : List Place :=
  f.context ++ f.params.map (·.place) ++ f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.place :: φ.operands.map Prod.snd) ++ b.instrs.flatMap (fun i => i.writes ++ i.action.reads) ++ b.last.operands ++ (b.last.handler.bind Handler.binding).toList

end Graph

/-- Of a graph and a tree: the variable of the tree is the one of the source that the other one is a version of. -/
def Tree.hintsFrom {Op Ask Op' Ask' : Type} (f : Graph.Function Op Ask) (g : Function Op' Ask') : Hints (Graph.Point Op Ask) (Point Op' Ask') :=
  let joins := Stmt.allJoins g.body 0 {}
  let blocks := Graph.blockMap f.blocks
  let live := f.live
  let places := f.places
  let params := f.context.map Place.id ++ f.params.map (·.place.id)
  let begin := live.getD f.entry {}
  { head := Point.joins joins
    ahead := true
    drops := false
    key := Point.number
    live := fun p _ => (Graph.Function.liveAt blocks live p |>.contains, fun _ => true)
    first := ((places.foldl (fun m x => if begin.contains x.id && !params.contains x.id then m.insert x.id (key x) else m) ({} : TreeMap Nat Nat)).toList)
    fuel := 4 * (places.length + (Stmt.allPlaces g.body).length + f.size) + 50 }

/-- Of two trees with the same variables. -/
def Tree.hints {Op Ask Op' Ask' : Type} (f : Function Op Ask) (g : Function Op' Ask') : Hints (Point Op Ask) (Point Op' Ask') :=
  let joins := Stmt.allJoins g.body 0 {}
  let params := f.context.map key ++ f.params.map (key ·.place)
  { head := Point.joins joins
    ahead := true
    key := Point.number
    live := fun _ _ => (fun _ => true, fun _ => true)
    first := (f.keys.toList.filter (!params.contains ·)).map fun x => (x, x)
    fuel := 4 * ((Stmt.allPlaces f.body).length + (Stmt.allPlaces g.body).length) + 50 }

namespace Tree

variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] (N : Known M)

/-- The tree does the same as the graph. -/
def agreesWith (f : Graph.Function M.Op M.Ask) (g : Function M.Op M.Ask) : Bool := match Search.plan f.chart g.chart (hintsFrom f g) N with
  | .ok plan => plan.holds f.chart g.chart
  | .error _ => false

theorem agreesWith_agrees {f : Graph.Function M.Op M.Ask} {g : Function M.Op M.Ask} (h : agreesWith N f g = true) : Agrees N (F := Graph.form M) (G := form M) f g := by
  unfold agreesWith at h
  split at h
  · exact .checked f.draws g.draws _ h
  · cases h

/-- The two trees do the same. -/
def agrees (f g : Function M.Op M.Ask) : Bool := match Search.plan f.chart g.chart (hints f g) N with
  | .ok plan => plan.holds f.chart g.chart
  | .error _ => false

theorem agrees_agrees {f g : Function M.Op M.Ask} (h : agrees N f g = true) : Agrees N (F := form M) (G := form M) f g := by
  unfold agrees at h
  split at h
  · exact .checked f.draws g.draws _ h
  · cases h

end Tree

end ReactCompiler
