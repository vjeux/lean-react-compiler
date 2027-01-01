import ReactCompiler.Flow.Checked

/-!
# What the search has to know of trees

Where ways come together in a tree, and which variables it has. As everything that only the search uses, nobody has to trust it.
-/

namespace ReactCompiler

open Std (TreeMap TreeSet)
open Rules (Role)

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

mutual

/-- The labels of all statements. -/
def Stmt.labels : Stmt Op Ask → List Nat
  | .instr _ => []
  | .terminal t l _ _ => (l.map Label.id).toList ++ t.labels
  | .scope s body => (s.earlyReturn.map EarlyReturn.label).toList ++ Stmt.allLabels body
  | .prunedScope _ body => Stmt.allLabels body

def Stmt.allLabels : List (Stmt Op Ask) → List Nat
  | [] => []
  | s :: ss => s.labels ++ Stmt.allLabels ss

def Terminal.labels : Terminal Op Ask → List Nat
  | .break l _ | .continue l _ => [l]
  | .return _ | .throw _ => []
  | .switch _ _ cs => Case.allLabels cs
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => Stmt.allLabels b
  | .if _ _ y n => Stmt.allLabels y ++ Stmt.someLabels n
  | .try b _ h => Stmt.allLabels b ++ Stmt.allLabels h

def Stmt.someLabels : Option (List (Stmt Op Ask)) → List Nat
  | some b => Stmt.allLabels b
  | none => []

def Case.allLabels : List (Case Op Ask) → List Nat
  | [] => []
  | ⟨_, b⟩ :: cs => Stmt.allLabels b ++ Case.allLabels cs

end

/-- A number that no variable has. -/
def Function.nextVariable (f : Function Op Ask) : Nat := (f.context ++ f.params.map (·.place) ++ Stmt.allPlaces f.body).foldl (fun n x => max n (max x.id x.decl + 1)) 0

mutual

/-- A number that no statement has, beginning with `n`. -/
def Stmt.ids : Stmt Op Ask → Nat → Nat
  | .instr i, n => max n (i.id + 1)
  | .terminal t _ id _, n => t.ids (max n (id + 1))
  | .scope _ body, n | .prunedScope _ body, n => Stmt.allIds body n

def Stmt.allIds : List (Stmt Op Ask) → Nat → Nat
  | [], n => n
  | s :: ss, n => Stmt.allIds ss (s.ids n)

def Terminal.ids : Terminal Op Ask → Nat → Nat
  | .break _ _, n | .continue _ _, n | .return _, n | .throw _, n => n
  | .switch _ _ cs, n => Case.allIds cs n
  | .doWhile b _ _, n | .while _ _ b, n | .for _ _ _ _ b, n | .forOf _ _ _ b, n | .forIn _ _ b, n | .label b, n => Stmt.allIds b n
  | .if _ _ y e, n => Stmt.someIds e (Stmt.allIds y n)
  | .try b _ h, n => Stmt.allIds h (Stmt.allIds b n)

def Stmt.someIds : Option (List (Stmt Op Ask)) → Nat → Nat
  | some b, n => Stmt.allIds b n
  | none, n => n

def Case.allIds : List (Case Op Ask) → Nat → Nat
  | [], n => n
  | ⟨_, b⟩ :: cs, n => Case.allIds cs (Stmt.allIds b n)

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

/-- Of a graph and a tree: the variable of the tree is the one of the source that the other one is a version of. -/
def Tree.hintsFrom {Op Ask Op' Ask' : Type} (f : Graph.Function Op Ask) (g : Function Op' Ask') : Hints (Graph.Point Op Ask) (Point Op' Ask') :=
  let joins := Stmt.allJoins g.body 0 {}
  let blocks := Graph.blockMap f.blocks
  let live := f.live
  let places := f.places
  let begin := live.getD f.entry {}
  { head := Point.joins joins
    ahead := true
    drops := false
    key := Point.number
    live := fun p _ => (Graph.Function.liveAt blocks live p |>.contains, fun _ => true)
    unset := begin.toList
    unset' := g.keys.toList
    fuel := 4 * (places.length + (Stmt.allPlaces g.body).length + f.size) + 50 }

/-- Of two trees with the same variables. -/
def Tree.hints {Op Ask Op' Ask' : Type} (f : Function Op Ask) (g : Function Op' Ask') : Hints (Point Op Ask) (Point Op' Ask') :=
  let joins := Stmt.allJoins g.body 0 {}
  { head := Point.joins joins
    ahead := true
    drops := false
    key := Point.number
    live := fun _ _ => (fun _ => true, fun _ => true)
    unset := f.keys.toList
    unset' := g.keys.toList
    fuel := 4 * ((Stmt.allPlaces f.body).length + (Stmt.allPlaces g.body).length) + 50 }

namespace Tree

section
variable {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask)

/-- The tree does the same as the graph. `role` says what the instructions are for the rules of React. -/
def agreesWith (f : Graph.Function Op Ask) (g : Function Op Ask) (role : Action Op → Role := fun _ => .computes) : Bool := match Search.plan N f.chart g.chart (hintsFrom f g) with
  | .ok plan => plan.holds N f.chart g.chart (Graph.Point.role role) (Point.role role)
  | .error _ => false

/-- The two trees do the same. -/
def agrees (f g : Function Op Ask) (role : Action Op → Role := fun _ => .computes) : Bool := match Search.plan N f.chart g.chart (hints f g) with
  | .ok plan => plan.holds N f.chart g.chart (Point.role role) (Point.role role)
  | .error _ => false

end

variable {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] (N : Known M)

theorem agreesWith_agrees {f : Graph.Function M.Op M.Ask} {g : Function M.Op M.Ask} {role : Action M.Op → Role} (h : agreesWith N.toKnows f g role = true) :
    Agrees N (F := Graph.form M) (G := form M) (Graph.At.role role) (At.role role) f g := by
  unfold agreesWith at h
  split at h
  · exact .checked f.draws g.draws (f.draws_roles role) (g.draws_roles role) _ h
  · cases h

theorem agrees_agrees {f g : Function M.Op M.Ask} {role : Action M.Op → Role} (h : agrees N.toKnows f g role = true) :
    Agrees N (F := form M) (G := form M) (At.role role) (At.role role) f g := by
  unfold agrees at h
  split at h
  · exact .checked f.draws g.draws (f.draws_roles role) (g.draws_roles role) _ h
  · cases h

omit [DecidableEq M.Op] [DecidableEq M.Ask] in
theorem agrees_itself (f : Function M.Op M.Ask) (role : Action M.Op → Role) : Agrees N (F := form M) (G := form M) (At.role role) (At.role role) f f :=
  .itself f.draws f.draws (f.draws_roles role) (f.draws_roles role)

/-- What the instruction at a place of a graph or a tree is, when `role` says it for each instruction. -/
def mixed (role : Action M.Op → Role) : ((Graph.form M).either (form M)).Place → Role := Sum.elim (Graph.At.role role) (At.role role)

/-- The new tree if it does the same, or else the old one. A function that is still a graph stays one. -/
def checked (N : Knows M.Op M.Ask) {F : Form M} (P : Program (F.either (form M))) (new : M.Fn → Function M.Op M.Ask → Function M.Op M.Ask) : Program (F.either (form M)) := fun f => match P f with
  | .inl g => .inl g
  | .inr t => .inr (if agrees N t (new f t) then new f t else t)

variable {N}

/-- Whatever the new trees are, the program does the same with those that pass the check. -/
theorem checked_correct {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (P : Program ((Graph.form M).either (form M))) (new : M.Fn → Function M.Op M.Ask → Function M.Op M.Ask) :
    Correct mem L P (checked N.toKnows P new) := .of_agrees hN (Form.either_maps (Graph.form_maps M) (form_maps M)) (role := fun _ => mixed fun _ => .computes) (role' := fun _ => mixed fun _ => .computes)
  fun f => by
  unfold checked
  cases P f with
  | inl g => exact (Graph.agrees_itself N g _).inl_inl
  | inr t =>
    by_cases h : agrees N.toKnows t (new f t) = true
    · simp only [h]; exact (agrees_agrees N h).inr_inr
    · simp only [h]; exact (agrees_itself N t _).inr_inr

end Tree

end ReactCompiler
