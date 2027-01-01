import ReactCompiler.Flow.Chart
import ReactCompiler.Rules

/-!
# The charts of a graph and of a tree

`Graph.Function.chart` and `Tree.Function.chart` draw a function, and `draws` says that the chart does the same as the function, turn by turn. What an instruction is for the rules of React
(`Role`) is said for the points of a chart, too.
-/

namespace ReactCompiler

open Rules (Role)

variable {M : Meaning}

/-- What the instruction at a place is, when it's said for the points. -/
def Chart.At.role {Point : Type} (r : Point → Role) : Chart.At M Point → Role
  | .inside p _ => r p
  | _ => .reads

/-- The same happens in this turn, and afterwards both are at places that belong together. -/
inductive Turn.Alike {A B : Type} (R : A → B → Prop) : Turn M A → Turn M B → Prop where
  | goes {p q} (h : R p q) : Alike R (.goes p) (.goes q)
  | runs {op vs} : Alike R (.runs op vs) (.runs op vs)
  | ends {e} : Alike R (.ends e) (.ends e)
  | stops : Alike R .stops .stops

/-- The chart `c` shows the function `b` as it is. `At` says which places belong together. -/
structure Chart.Draws {Point : Type} (c : Chart M.Op M.Ask Point) {F : Form M} (b : F.Body) where
  At : F.Place → Chart.At M Point → Prop
  enter : ∀ vs, At (F.enter b vs) ((Chart.form M Point).enter c vs)
  turn : ∀ {p q}, At p q → Turn.Alike At (F.turn b p) (c.turn q)
  after : ∀ {p q op vs}, At p q → c.turn q = .runs op vs → ∀ e, At (F.after b p e) (c.after q e)
  map : ∀ {p q} (k : M.Value → M.Value), At p q → At (F.map k p) (q.map k)

namespace Chart.Draws
variable {P Q : Type} {c : Chart M.Op M.Ask P} {d : Chart M.Op M.Ask Q} {F G : Form M} {a : F.Body} {b : G.Body} {mem : Memory M}

/-- The instructions of the function are what those of its chart are. -/
def Roles (h : c.Draws a) (r : P → Role) (role : F.Place → Role) : Prop := ∀ {p p'}, h.At p p' → role p = p'.role r

/-- What holds of the instructions of two charts holds of those of the functions. -/
structure Shown (ha : c.Draws a) (hb : d.Draws b) (J : Pairing (Chart.form M P) (Chart.form M Q)) (J' : Pairing F G) : Prop where
  left : ∀ {p p' op vs}, ha.At p p' → J.left p' op vs → J'.left p op vs
  right : ∀ {q q' op ws}, hb.At q q' → J.right q' op ws → J'.right q op ws
  both : ∀ {p p' op vs q q' op' ws}, ha.At p p' → hb.At q q' → J.both p' op vs q' op' ws → J'.both p op vs q op' ws

theorem same_turn (h : d.Draws b) {q : G.Place} {q' : Chart.At M Q} (hq : h.At q q') {t : Turn M (Chart.At M Q)} (ht : d.turn q' = t) : Turn.Alike h.At (G.turn b q) t := ht ▸ h.turn hq

theorem Shown.moves {h : c.Draws a} {hb : d.Draws b} {J : Pairing (Chart.form M P) (Chart.form M Q)} {J' : Pairing F G} (hj : h.Shown hb J J') {o : Past mem} {n : Nat} {p : F.Place}
    {p' p'' : (Chart.form M P).Place} {u u' : M.World} (hp : h.At p p') (hm : Moves (F := Chart.form M P) J.left c o n p' u p'' u') : ∃ r, Moves J'.left a o n p u r u' ∧ h.At r p'' := by
  induction hm generalizing p with
  | here => exact ⟨p, .here, hp⟩
  | goes ht _ ih =>
    have := h.same_turn hp ht
    generalize ht' : F.turn a p = t at this
    cases this with
    | goes hq' =>
      obtain ⟨r, hr, hr'⟩ := ih hq'
      exact ⟨r, .goes ht' hr, hr'⟩
  | runs ht hl hg hs hk _ ih =>
    have := h.same_turn hp ht
    generalize ht' : F.turn a p = t at this
    cases this with
    | runs =>
      obtain ⟨r, hr, hr'⟩ := ih (h.after hp ht _)
      exact ⟨r, .runs ht' (hj.left hp hl) hg hs hk hr, hr'⟩

theorem halts (h : c.Draws a) {o : Past mem} {p : F.Place} {p' : Chart.At M P} {u : M.World} (hp : h.At p p') (hs : Halts (F := Chart.form M P) c o p' u) : Halts a o p u := by
  rcases hs with ht | ⟨op, vs, g, ht, hg, hs⟩
  · have := h.same_turn hp ht
    generalize ht' : F.turn a p = t at this
    cases this
    exact .inl ht'
  · have := h.same_turn hp ht
    generalize ht' : F.turn a p = t at this
    cases this
    exact .inr ⟨op, vs, g, ht', hg, hs⟩

/-- When two charts go along with each other, so do the functions that they show. -/
def simulates {L : Likeness M} {K : Recalls L mem} (ha : c.Draws a) (hb : d.Draws b) {J : Pairing (Chart.form M P) (Chart.form M Q)} {J' : Pairing F G} (hj : ha.Shown hb J J')
    (h : Simulates K (F := Chart.form M P) (G := Chart.form M Q) J c d) : Simulates K J' a b where
  At m r p q := ∃ p' q', ha.At p p' ∧ hb.At q q' ∧ h.At m r p' q'
  Waits m calm p q := ∃ p' q', ha.At p p' ∧ hb.At q q' ∧ (∃ op vs, c.turn p' = .runs op vs) ∧ (∃ op vs, d.turn q' = .runs op vs) ∧ h.Waits m calm p' q'
  enter hp := have ⟨r, hr⟩ := h.enter hp; ⟨r, _, _, ha.enter _, hb.enter _, hr⟩
  after := by
    rintro m calm p q d e ⟨p', q', hp, hq, ⟨_, _, hc⟩, ⟨_, _, hd⟩, hw⟩ he hv
    obtain ⟨r, hr⟩ := h.after hw he hv
    exact ⟨r, _, _, ha.after hp hc _, hb.after hq hd _, hr⟩
  later := by
    rintro m n calm p q ⟨p', q', hp, hq, hc, hd, hw⟩ hl
    exact ⟨p', q', hp, hq, hc, hd, h.later hw hl⟩
  swaps := by
    rintro m n s t r p q ⟨p', q', hp, hq, hr⟩ hs
    exact ⟨_, _, ha.map _ hp, hb.map _ hq, h.swaps hr hs⟩
  swapsWaiting := by
    rintro m n s t calm p q ⟨p', q', hp, hq, hc, hd, hw⟩ hs
    exact ⟨_, _, ha.map _ hp, hb.map _ hq, hc.elim fun _ ⟨_, h⟩ => Chart.runs_map _ h, hd.elim fun _ ⟨_, h⟩ => Chart.runs_map _ h, h.swapsWaiting hw hs⟩
  turn := by
    rintro m r p q u w o o' ⟨p', q', hp, hq, hr⟩ hw
    cases h.turn hr hw with
    | stops hm hs =>
      obtain ⟨p₁, hm, hp₁⟩ := hj.moves hp hm
      exact .stops hm (ha.halts hp₁ hs)
    | goes ht hm hn hl hw' hr' =>
      have := hb.same_turn hq ht
      generalize ht' : G.turn b q = t at this
      cases this with
      | goes hq' =>
        obtain ⟨p₁, hm, hp₁⟩ := hj.moves hp hm
        exact .goes ht' hm hn hl hw' ⟨_, _, hp₁, hq', hr'⟩
    | alone ht hright hh hs hm hn hl hw' hr' =>
      have := hb.same_turn hq ht
      generalize ht' : G.turn b q = t at this
      cases this with
      | runs =>
        obtain ⟨p₁, hm, hp₁⟩ := hj.moves hp hm
        exact .alone ht' (hj.right hq hright) hh hs hm hn hl hw' ⟨_, _, hp₁, hb.after hq ht _, hr'⟩
    | runs ht hm ht' hboth hg hh hl hgo hc hr' =>
      have := hb.same_turn hq ht
      generalize ht₂ : G.turn b q = t at this
      cases this with
      | runs =>
        obtain ⟨p₁, hm, hp₁⟩ := hj.moves hp hm
        have := ha.same_turn hp₁ ht'
        generalize ht₁ : F.turn a p₁ = t at this
        cases this with
        | runs => exact .runs ht₂ hm ht₁ (hj.both hp₁ hq hboth) hg hh hl hgo hc ⟨_, _, hp₁, hq, ⟨_, _, ht'⟩, ⟨_, _, ht⟩, hr'⟩
    | ends ht hm ht' hl hw' he =>
      have := hb.same_turn hq ht
      generalize ht₂ : G.turn b q = t at this
      cases this
      obtain ⟨p₁, hm, hp₁⟩ := hj.moves hp hm
      have := ha.same_turn hp₁ ht'
      generalize ht₁ : F.turn a p₁ = t at this
      cases this
      exact .ends ht₂ hm ht₁ hl hw' he

end Chart.Draws

/-! ## The graph -/

namespace Graph

/-- A point of a graph: in a block, with the instructions that are left. -/
inductive Point (Op Ask : Type) where
  | block (id : Nat) (rest : List (Instr Op)) (last : Terminal Ask)
  /-- A block that isn't there. -/
  | lost
deriving DecidableEq

/-- What the instruction at a point is, when `role` says it for each instruction. -/
def Point.role {Op Ask : Type} (role : Action Op → Role) : Point Op Ask → Role
  | .block _ (i :: _) _ => role i.action
  | _ => .reads

/-- The same at a place. -/
def At.role (role : Action M.Op → Role) : At M → Role
  | .block _ (i :: _) _ _ => role i.action
  | _ => .reads

namespace Function

section
variable {Op Ask : Type} (f : Function Op Ask)

/-- The way from one block to another. -/
def edge (source target : Nat) : Chart.Edge (Point Op Ask) := match f.block? target with
  | some b => ⟨b.phis.map fun φ => (φ.place.id, match φ.operands.lookup source with
      | some y => .var y.id
      | none => .nothing), .block b.id b.instrs b.last⟩
  | none => ⟨[], .lost⟩

def chart : Chart Op Ask (Point Op Ask) where
  params := f.context.map Place.id ++ f.params.map (·.place.id)
  start := f.edge f.entry f.entry
  act
    | .lost => .stops
    | .block b (i :: rest) last => match i.action with
      | .load y => .goes ⟨[(i.lvalue.id, .var y.id)], .block b rest last⟩
      | .store _ x y => .goes ⟨[(i.lvalue.id, .var y.id), (x.id, .var y.id)], .block b rest last⟩
      | .declare _ x => .goes ⟨[(i.lvalue.id, .undefined), (x.id, .undefined)], .block b rest last⟩
      | .op o args _ targets =>
        .runs o (args.map Place.id) i.lvalue.id (targets.map Place.id) (.block b rest last) (last.handler.map fun h => (h.binding.map Place.id, f.edge b h.block))
    | .block b [] last => match last.exit with
      | .stops => .stops
      | .throws x => .throws x.id
      | .returns x => .returns (.var x.id)
      | .goes t => .goes (f.edge b t)
      | .asks ask x yes no => .asks ask x.id (f.edge b yes) (f.edge b no)
      | .picks ask x arms otherwise => .picks ask x.id (arms.map fun (y, t) => (y.id, f.edge b t)) (f.edge b otherwise)

end

/-- The places of a graph and of its chart. -/
inductive Shows : At M → Chart.At M (Point M.Op M.Ask) → Prop where
  | block {b rest last vars} : Shows (.block b rest last vars) (.inside (.block b rest last) vars)
  | ends {e} : Shows (.ends e) (.ends e)
  | lost {vars} : Shows .stops (.inside .lost vars)

theorem enter_eq (phis : List Phi) (source : Nat) (vars : Vars M) :
    Phi.enter phis source vars = Chart.move (phis.map fun φ => (φ.place.id, match φ.operands.lookup source with
      | some y => .var y.id
      | none => .nothing)) vars := by
  funext x
  simp only [Phi.enter, Chart.move]
  induction phis with
  | nil => rfl
  | cons φ phis ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : φ.place.id = x
    · have h₁ : (φ.place.id == x) = true := by simp [h]
      have h₂ : (x == φ.place.id) = true := by simp [h]
      rw [h₁, h₂]
      cases h : φ.operands.lookup source <;> simp only [h, Chart.Source.get] <;> rfl
    · have h₁ : (φ.place.id == x) = false := by simp [h]
      have h₂ : (x == φ.place.id) = false := by simp [Ne.symm h]
      rw [h₁, h₂]
      exact ih

variable (f : Function M.Op M.Ask)

theorem shows_jump (source target : Nat) (vars : Vars M) : Shows (f.jump source target vars) ((f.edge source target).enter vars) := by
  simp only [jump, edge]
  cases f.block? target with
  | none => exact .lost
  | some b =>
    simp only [Chart.Edge.enter, enter_eq]
    exact .block

theorem pick_map {α β : Type} (g : α → β) (vars : Vars M) (ask : M.Ask) (v : M.Value) (otherwise : α) (arms : List (Nat × α)) :
    vars.pick ask v (g otherwise) (arms.map fun (y, a) => (y, g a)) = (vars.pick ask v otherwise arms).map g := by
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    simp only [List.map_cons, Vars.pick, ih]
    cases vars arm.1 with
    | none => rfl
    | some w => simp only [Option.bind_some]; split <;> rfl

/-- The chart of a graph shows it as it is. -/
def draws : Chart.Draws f.chart (F := form M) f where
  At := Shows
  enter vs := f.shows_jump _ _ _
  turn {p q} h := by
    cases h with
    | ends => exact .ends
    | lost => exact .stops
    | @block b rest last vars =>
      cases rest with
      | nil =>
        simp only [form, turn, Chart.turn, chart, leave]
        cases last.exit with
        | stops => exact .stops
        | throws x => dsimp only; cases vars x.id with
          | none => exact .stops
          | some v => exact .ends
        | returns x => dsimp only [Chart.Source.get]; cases vars x.id with
          | none => exact .stops
          | some v => exact .ends
        | goes t => exact .goes (f.shows_jump _ _ _)
        | asks ask x yes no => dsimp only; cases vars x.id with
          | none => exact .stops
          | some v => dsimp only; split <;> exact .goes (f.shows_jump _ _ _)
        | picks ask x arms otherwise =>
          dsimp only
          have : (arms.map fun (y, t) => (y.id, f.edge b t)) = (arms.map fun (y, t) => (y.id, t)).map fun (y, t) => (y, f.edge b t) := by simp
          rw [this]
          cases vars x.id with
          | none => exact .stops
          | some v =>
            simp only [Option.bind_some, pick_map (f.edge b)]
            cases vars.pick ask v otherwise (arms.map fun (y, t) => (y.id, t)) with
            | none => exact .stops
            | some t => exact .goes (f.shows_jump _ _ _)
      | cons i rest =>
        simp only [form, turn, Chart.turn, chart]
        cases i.action with
        | load y =>
          simp only [Action.act, Chart.Edge.enter, Chart.move_cons, Chart.move_nil]
          exact .goes .block
        | store _ x y =>
          simp only [Action.act, Chart.Edge.enter, Chart.move_cons, Chart.move_nil]
          exact .goes .block
        | declare _ x =>
          simp only [Action.act, Chart.Edge.enter, Chart.move_cons, Chart.move_nil]
          exact .goes .block
        | op o args _ targets =>
          simp only [Action.act]
          cases vars.read (args.map Place.id) with
          | none => exact .stops
          | some vs => exact .runs
  after {p q op vs} h ht e := by
    cases h with
    | ends => cases ht
    | lost => cases ht
    | @block b rest last vars =>
      cases rest with
      | nil =>
        simp only [Chart.turn, chart] at ht
        cases hx : last.exit <;> simp only [hx] at ht <;> (try (split at ht)) <;> cases ht
      | cons i rest =>
        simp only [Chart.turn, chart] at ht
        simp only [form, Function.after, Chart.after, chart]
        cases hx : i.action with
        | load y => simp only [hx] at ht; cases ht
        | store _ x y => simp only [hx] at ht; cases ht
        | declare _ x => simp only [hx] at ht; cases ht
        | op o args _ targets =>
          cases e with
          | value v => simp only [hx, Action.targets]; exact .block
          | thrown v =>
            dsimp only
            cases last.handler with
            | none => exact .ends
            | some h =>
              obtain ⟨b', x⟩ := h
              cases x <;> exact f.shows_jump _ _ _
  map {p q} k h := by cases h <;> constructor

theorem draws_roles (role : Action M.Op → Role) : f.draws.Roles (Point.role role) (At.role role) := fun {p q} (h : Shows p q) => by
  cases h with
  | @block b rest last vars => cases rest <;> rfl
  | ends | lost => rfl

end Function

end Graph

/-! ## The tree -/

namespace Tree

/-- What runs now. The value, if there is one, is the variable 0. -/
inductive Spot (Op Ask : Type) where
  | stmts (rest : List (Stmt Op Ask))
  | value (value : Value Op Ask)
  | given (short : Bool)
deriving DecidableEq

structure Point (Op Ask : Type) where
  spot : Spot Op Ask
  around : List (Frame Op Ask)
deriving DecidableEq

/-- What the instruction at a point is, when `role` says it for each instruction. -/
def Point.role {Op Ask : Type} (role : Action Op → Role) : Point Op Ask → Role
  | ⟨.value (.action a), _⟩ => role a
  | _ => .reads

/-- The same at a place. -/
def At.role (role : Action M.Op → Role) : At M → Role
  | .inside (.value (.action a)) _ _ => role a
  | _ => .reads

section
variable {Op Ask : Type}

/-- The number of a variable in the chart. -/
def key (x : Place) : Nat := x.decl + 1

/-- Writes a variable, if there is one. -/
def writes (x : Option Place) (s : Chart.Source) : List (Nat × Chart.Source) := match x with
  | some x => [(key x, s)]
  | none => []

def Loop.point (loop : Loop Op Ask) (around : List (Frame Op Ask)) : Point Op Ask := match loop.update with
  | some u => ⟨.value u, .update loop :: around⟩
  | none => ⟨.value loop.test, .test loop :: around⟩

def Terminal.act (label : Option Label) (around : List (Frame Op Ask)) : Terminal Op Ask → Chart.Act Op Ask (Point Op Ask)
  | .break l how => match how with
    | .implicit => .goes ⟨[], .stmts [], around⟩
    | _ => match breaks (if how = .labeled then some l else none) around with
      | some around => .goes ⟨[], .stmts [], around⟩
      | none => .stops
  | .continue l how => match how with
    | .implicit => .goes ⟨[], .stmts [], around⟩
    | _ => match continues (if how = .labeled then some l else none) around with
      | some (loop, around) => .goes ⟨[], loop.point around⟩
      | none => .stops
  | .return x => .returns (.var (key x))
  | .throw x => match catches around with
    | some (y, handler, around) => .goes ⟨writes y (.var (key x)), .stmts handler, around⟩
    | none => .throws (key x)
  | .switch ask x cases => .picks ask (key x) ((Case.arms cases).map fun (y, body) => (key y, ⟨[], .stmts body, .switch :: labeled label around⟩))
      ⟨[], .stmts (Case.default cases), .switch :: labeled label around⟩
  | .doWhile body ask test => .goes ⟨[], .stmts body, .body { label := Label.written label, ask, test, body } :: around⟩
  | .while ask test body => .goes ⟨[], .value test, .test { label := Label.written label, ask, test, body } :: around⟩
  | .for init ask test update body => .goes ⟨[], .value init, .init { label := Label.written label, ask, test, update, body } :: around⟩
  | .forOf init ask test body => .goes ⟨[], .value init, .init { label := Label.written label, ask, test, body } :: around⟩
  | .forIn ask init body => .goes ⟨[], .value init, .test { label := Label.written label, ask, test := init, body } :: around⟩
  | .if ask x yes no => .asks ask (key x) ⟨[], .stmts yes, labeled label around⟩ ⟨[], .stmts (no.getD []), labeled label around⟩
  | .label body => .goes ⟨[], .stmts body, labeled label around⟩
  | .try body x handler => .goes ⟨[], .stmts body, .try x handler :: labeled label around⟩

def Point.act : Point Op Ask → Chart.Act Op Ask (Point Op Ask)
  | ⟨.stmts [], around⟩ => match around with
    | [] => .returns .undefined
    | .stmts rest :: around => .goes ⟨[], .stmts rest, around⟩
    | .body loop :: around => .goes ⟨[], loop.point around⟩
    | .label _ :: around | .switch :: around | .try _ _ :: around => .goes ⟨[], .stmts [], around⟩
    | .scope s :: around => match s.earlyReturn with
      | none => .goes ⟨[], .stmts [], around⟩
      | some r => .asks r.ask (key r.test) ⟨[], .stmts [.terminal (.return r.value)], []⟩ ⟨[], .stmts [], around⟩
    | _ => .stops
  | ⟨.stmts (s :: rest), around⟩ => match s with
    | .instr i => .goes ⟨[], .value i.value, .assign i.lvalue rest :: around⟩
    | .scope s body => .goes ⟨[], .stmts body, .scope s :: .stmts rest :: around⟩
    | .prunedScope _ body => .goes ⟨[], .stmts body, .stmts rest :: around⟩
    | .terminal t label _ _ => t.act label (.stmts rest :: around)
  | ⟨.given short, around⟩ => match around with
    | .assign x rest :: around => .goes ⟨writes x (.var 0), .stmts rest, around⟩
    | .before x rest w :: around => .goes ⟨writes x (.var 0), .value (.sequence rest w), around⟩
    | .logical ask right :: around => .asks ask 0 ⟨[], .given false, around⟩ ⟨[], .value right, around⟩
    | .conditional ask yes no :: around => .asks ask 0 ⟨[], .value yes, around⟩ ⟨[], .value no, around⟩
    | .optional ask x rest :: around =>
      if short then .goes ⟨[], .given true, around⟩
      else .asks ask 0 ⟨writes x (.var 0), .value rest, around⟩ ⟨(0, .undefined) :: writes x (.var 0), .given true, around⟩
    | .init loop :: around | .update loop :: around => .goes ⟨[], .value loop.test, .test loop :: around⟩
    | .test loop :: around => .asks loop.ask 0 ⟨[], .stmts loop.body, .body loop :: around⟩ ⟨[], .stmts [], around⟩
    | _ => .stops
  | ⟨.value v, around⟩ => match v with
    | .action a => match a with
      | .load y => .goes ⟨[(0, .var (key y))], .given false, around⟩
      | .store _ x y => .goes ⟨[(0, .var (key y)), (key x, .var (key y))], .given false, around⟩
      | .declare _ x => .goes ⟨[(0, .undefined), (key x, .undefined)], .given false, around⟩
      | .op o args _ targets =>
        .runs o (args.map key) 0 (targets.map key) ⟨.given false, around⟩ ((catches around).map fun (x, handler, around) => (x.map key, ⟨[], .stmts handler, around⟩))
    | .logical ask left right => .goes ⟨[], .value left, .logical ask right :: around⟩
    | .conditional ask test yes no => .goes ⟨[], .value test, .conditional ask yes no :: around⟩
    | .sequence [] v => .goes ⟨[], .value v, around⟩
    | .sequence (i :: rest) v => .goes ⟨[], .value i.value, .before i.lvalue rest v :: around⟩
    | .optional _ ask object rest => .goes ⟨[], .value object.value, .optional ask object.lvalue rest :: around⟩

def Function.chart (f : Function Op Ask) : Chart Op Ask (Point Op Ask) where
  params := f.context.map key ++ f.params.map (key ·.place)
  start := ⟨[], .stmts f.body, []⟩
  act := Point.act

end

/-- The chart's variables are those of the tree, but for the value that is there. -/
def Keeps (vars ws : Vars M) : Prop := ∀ d, ws (d + 1) = vars d

/-- The places of a tree and of its chart. -/
inductive Shows : At M → Chart.At M (Point M.Op M.Ask) → Prop where
  | stmts {rest around vars ws} (h : Keeps vars ws) : Shows (.inside (.stmts rest) around vars) (.inside ⟨.stmts rest, around⟩ ws)
  | value {v around vars ws} (h : Keeps vars ws) : Shows (.inside (.value v) around vars) (.inside ⟨.value v, around⟩ ws)
  | given {short v around vars ws} (h : Keeps vars ws) (h₀ : ws 0 = v) : Shows (.inside (.given short v) around vars) (.inside ⟨.given short, around⟩ ws)
  | ends {e} : Shows (.ends e) (.ends e)
  | stops : Shows .stops .stops

namespace Keeps
variable {vars ws : Vars M} (h : Keeps vars ws)
include h

theorem key (x : Place) : ws (key x) = vars x.decl := h x.decl

theorem map (k : M.Value → M.Value) : Keeps (vars.map k) (ws.map k) := fun d => congrArg (Option.map k) (h d)

theorem set (x : Place) (v : Option M.Value) : Keeps (vars.set x.decl v) (ws.set (Tree.key x) v) := fun d => by
  simp only [Vars.set, Tree.key, Nat.add_right_cancel_iff, h d]

theorem zero (v : Option M.Value) : Keeps vars (ws.set 0 v) := fun d => by simp [Vars.set, h d]

theorem setAll (xs : List Place) (vs : List M.Value) : Keeps (vars.setAll (xs.map Place.decl) vs) (ws.setAll (xs.map Tree.key) vs) := by
  induction xs generalizing vars ws vs with
  | nil => exact h
  | cons x xs ih => exact ih (h.set x _) _

theorem finish (v : M.Value) (xs : List Place) :
    (ws.finish v (xs.map Tree.key)).1 = (vars.finish v (xs.map Place.decl)).1 ∧ Keeps (vars.finish v (xs.map Place.decl)).2 (ws.finish v (xs.map Tree.key)).2 := by
  cases xs with
  | nil => exact ⟨rfl, h⟩
  | cons x xs => exact ⟨rfl, h.setAll (x :: xs) _⟩

theorem read (xs : List Place) : ws.read (xs.map Tree.key) = vars.read (xs.map Place.decl) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Vars.read, ih, h.key]

theorem move (x : Option Place) (s : Chart.Source) : Keeps (write vars x (s.get ws)) (Chart.move (writes x s) ws) := by
  cases x with
  | none => exact h
  | some x => simp only [writes, Chart.move_cons, Chart.move_nil, write]; exact h.set x _

end Keeps

theorem Loop.shows (loop : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) {vars ws : Vars M} (h : Keeps vars ws) :
    Shows (loop.again around vars) (Chart.Edge.enter ⟨[], loop.point around⟩ ws) := by
  simp only [Loop.again, Loop.point]
  cases loop.update with
  | none => exact .value h
  | some u => exact .value h

theorem shows_choose {ws : Vars M} (ask : M.Ask) (v : Option M.Value) {yes no : At M} {yes' no' : Chart.Edge (Point M.Op M.Ask)}
    (hy : Shows yes (yes'.enter ws)) (hn : Shows no (no'.enter ws)) :
    Turn.Alike Shows (choose ask v yes no) (match v with
      | some v => .goes (if M.answer ask [v] then yes'.enter ws else no'.enter ws)
      | none => .stops) := by
  cases v with
  | none => exact .stops
  | some v => simp only [choose]; split <;> exact .goes ‹_›

theorem Keeps.pick {vars ws : Vars M} (h : Keeps vars ws) (ask : M.Ask) (v : M.Value) {α β : Type} (g : α → β) (otherwise : α) (arms : List (Place × α)) :
    ws.pick ask v (g otherwise) (arms.map fun (y, a) => (Tree.key y, g a)) = (vars.pick ask v otherwise (arms.map fun (y, a) => (y.decl, a))).map g := by
  induction arms with
  | nil => rfl
  | cons arm arms ih =>
    simp only [List.map_cons, Vars.pick, ih, h.key]
    cases vars arm.1.decl with
    | none => rfl
    | some w => simp only [Option.bind_some]; split <;> rfl

theorem Terminal.shows (label : Option Label) (around : List (Frame M.Op M.Ask)) {vars ws : Vars M} (h : Keeps vars ws) (t : Terminal M.Op M.Ask)
    (c : Chart M.Op M.Ask (Point M.Op M.Ask)) (p : Point M.Op M.Ask) (hc : c.act p = t.act label around) : Turn.Alike Shows (t.turn label around vars) (c.turn (.inside p ws)) := by
  simp only [Chart.turn, hc]
  cases t with
  | «break» l how =>
    cases how with
    | implicit => exact .goes (.stmts h)
    | labeled => simp only [Terminal.turn, Terminal.act]; cases breaks _ around with
      | none => exact .stops
      | some around => exact .goes (.stmts h)
    | unlabeled => simp only [Terminal.turn, Terminal.act]; cases breaks _ around with
      | none => exact .stops
      | some around => exact .goes (.stmts h)
  | «continue» l how =>
    cases how with
    | implicit => exact .goes (.stmts h)
    | labeled => simp only [Terminal.turn, Terminal.act]; cases continues _ around with
      | none => exact .stops
      | some r => exact .goes (r.1.shows r.2 h)
    | unlabeled => simp only [Terminal.turn, Terminal.act]; cases continues _ around with
      | none => exact .stops
      | some r => exact .goes (r.1.shows r.2 h)
  | «return» x =>
    simp only [Terminal.turn, Terminal.act, Chart.Source.get, h.key]
    cases vars x.decl with
    | none => exact .stops
    | some v => exact .ends
  | throw x =>
    simp only [Terminal.turn, Terminal.act]
    cases catches around with
    | none =>
      simp only [h.key]
      cases vars x.decl with
      | none => exact .stops
      | some v => exact .ends
    | some r =>
      have := h.move r.1 (.var (key x))
      simp only [Chart.Source.get, h.key] at this
      exact .goes (.stmts this)
  | switch ask x cases =>
    simp only [Terminal.turn, Terminal.act, h.key]
    cases vars x.decl with
    | none => exact .stops
    | some v =>
      simp only [Option.bind_some]
      rw [h.pick ask v (fun body => (⟨[], .stmts body, .switch :: labeled label around⟩ : Chart.Edge (Point M.Op M.Ask)))]
      cases vars.pick ask v (Case.default cases) ((Case.arms cases).map fun (y, body) => (y.decl, body)) with
      | none => exact .stops
      | some body => exact .goes (.stmts h)
  | doWhile body ask test => exact .goes (.stmts h)
  | «while» ask test body => exact .goes (.value h)
  | «for» init ask test update body => exact .goes (.value h)
  | forOf init ask test body => exact .goes (.value h)
  | forIn ask init body => exact .goes (.value h)
  | «if» ask x yes no => simp only [Terminal.turn, Terminal.act, h.key]; exact shows_choose ask _ (.stmts h) (.stmts h)
  | label body => exact .goes (.stmts h)
  | «try» body x handler => exact .goes (.stmts h)

theorem Terminal.act_runs (label : Option Label) (around : List (Frame M.Op M.Ask)) (t : Terminal M.Op M.Ask) {op args result targets next caught} :
    t.act label around ≠ .runs op args result targets next caught := by
  cases t <;> simp only [Terminal.act] <;> (repeat' split) <;> nofun

/-- Only an instruction runs. -/
theorem Point.act_runs {p : Point M.Op M.Ask} {op args result targets next caught} (h : p.act = .runs op args result targets next caught) :
    ∃ args' kind targets' around, p = ⟨.value (.action (.op op args' kind targets')), around⟩ := by
  obtain ⟨spot, around⟩ := p
  cases spot with
  | stmts rest =>
    cases rest with
    | nil =>
      cases around with
      | nil => cases h
      | cons frame around =>
        cases frame <;> simp only [Point.act] at h <;> (try split at h) <;> cases h
    | cons s rest =>
      cases s with
      | terminal t label _ _ => exact absurd h (t.act_runs _ _)
      | instr | scope | prunedScope => cases h
  | value v =>
    cases v with
    | action a =>
      cases a with
      | op o args kind targets => cases h; exact ⟨_, _, _, _, rfl⟩
      | load | store | declare => cases h
    | sequence before => cases before <;> cases h
    | logical | conditional | optional => cases h
  | given short =>
    cases around with
    | nil => cases h
    | cons frame around => cases frame <;> simp only [Point.act] at h <;> (try split at h) <;> cases h

theorem shows_done (around : List (Frame M.Op M.Ask)) {vars ws : Vars M} (h : Keeps vars ws) (f : Function M.Op M.Ask) :
    Turn.Alike Shows (done vars around) (f.chart.turn (.inside ⟨.stmts [], around⟩ ws)) := by
  simp only [Chart.turn, Function.chart]
  cases around with
  | nil => exact .ends
  | cons frame around =>
    cases frame with
    | stmts rest => exact .goes (.stmts h)
    | body loop => exact .goes (loop.shows around h)
    | label | switch | «try» => exact .goes (.stmts h)
    | scope s =>
      simp only [done, Point.act]
      cases s.earlyReturn with
      | none => exact .goes (.stmts h)
      | some r => simp only [h.key]; exact shows_choose _ _ (.stmts h) (.stmts h)
    | assign | before | logical | conditional | optional | init | test | update => exact .stops

theorem shows_give (short : Bool) (around : List (Frame M.Op M.Ask)) {vars ws : Vars M} (h : Keeps vars ws) (f : Function M.Op M.Ask) :
    Turn.Alike Shows (give short (ws 0) vars around) (f.chart.turn (.inside ⟨.given short, around⟩ ws)) := by
  simp only [Chart.turn, Function.chart]
  cases around with
  | nil => exact .stops
  | cons frame around =>
    cases frame with
    | assign x rest => exact .goes (.stmts (h.move x (.var 0)))
    | before x rest w => exact .goes (.value (h.move x (.var 0)))
    | logical ask right => exact shows_choose _ _ (.given h rfl) (.value h)
    | conditional ask yes no => exact shows_choose _ _ (.value h) (.value h)
    | optional ask x rest =>
      simp only [give, Point.act]
      cases short with
      | true => exact .goes (.given h rfl)
      | false =>
        refine shows_choose _ _ (.value (h.move x (.var 0))) ?_
        simp only [Chart.Edge.enter, Chart.move_cons]
        exact .given ((h.move x (.var 0)).zero _) (by simp [Vars.set, Chart.Source.get])
    | init loop | update loop => exact .goes (.value h)
    | test loop => exact shows_choose _ _ (.stmts h) (.stmts h)
    | stmts | body | label | switch | «try» | scope => exact .stops

/-- The chart of a tree shows it as it is. -/
def Function.draws (f : Function M.Op M.Ask) : Chart.Draws f.chart (F := form M) f where
  At := Shows
  enter vs := .stmts (by
    have : Keeps (Vars.empty (M := M)) Vars.empty := fun _ => rfl
    have := this.setAll (f.context ++ f.params.map (·.place)) vs
    simp only [List.map_append, List.map_map] at this
    exact this)
  turn {p q} h := by
    cases h with
    | ends => exact .ends
    | stops => exact .stops
    | @stmts rest around vars ws h =>
      cases rest with
      | nil => exact shows_done around h f
      | cons s rest =>
        cases s with
        | instr i => exact .goes (.value h)
        | terminal t label _ _ => exact t.shows label (.stmts rest :: around) h _ _ rfl
        | scope s body => exact .goes (.stmts h)
        | prunedScope s body => exact .goes (.stmts h)
    | @value v around vars ws h =>
      cases v with
      | action a =>
        cases a with
        | load y => 
          refine .goes ?_
          simp only [Chart.Edge.enter, Chart.move_cons, Chart.move_nil]
          exact .given (h.zero _) (by simp [Vars.set, Chart.Source.get, h.key])
        | store _ x y =>
          refine .goes ?_
          simp only [Chart.Edge.enter, Chart.move_cons, Chart.move_nil, Chart.Source.get, h.key]
          exact .given ((h.set x _).zero _) (by simp [Vars.set])
        | declare _ x =>
          refine .goes ?_
          simp only [Chart.Edge.enter, Chart.move_cons, Chart.move_nil, Chart.Source.get]
          exact .given ((h.set x _).zero _) (by simp [Vars.set])
        | op o args _ targets =>
          simp only [form, turn, Action.act, Chart.turn, Function.chart, Point.act, h.read]
          cases vars.read (args.map Place.decl) with
          | none => exact .stops
          | some vs => exact .runs
      | logical ask left right => exact .goes (.value h)
      | conditional ask test yes no => exact .goes (.value h)
      | sequence before v => cases before <;> exact .goes (.value h)
      | optional _ ask object rest => exact .goes (.value h)
    | @given short v around vars ws h h₀ => subst h₀; exact shows_give short around h f
  after {p q op vs} h ht e := by
    have {point ws} (ht : f.chart.turn (.inside point ws) = .runs op vs) := Point.act_runs (Chart.turn_runs ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    cases h with
    | ends | stops => cases ht
    | stmts | given => obtain ⟨_, _, _, _, h⟩ := this ht; cases h
    | @value v around vars ws h =>
      obtain ⟨args, kind, targets, _, hp⟩ := this ht
      cases hp
      cases e with
      | value v =>
        obtain ⟨h₁, h₂⟩ := h.finish v targets
        refine .given (h₂.zero _) ?_
        simp only [Vars.set, ite_true, h₁]
        rfl
      | thrown v =>
        simp only [form, after, Chart.after, Function.chart, Point.act]
        cases catches around with
        | none => exact .ends
        | some r =>
          obtain ⟨x, handler, around⟩ := r
          cases x with
          | none => exact .stmts h
          | some x => exact .stmts (h.set x _)
  map {p q} k h := by
    cases h with
    | stmts h => exact .stmts (h.map k)
    | value h => exact .value (h.map k)
    | given h h₀ => exact .given (h.map k) (congrArg (Option.map k) h₀)
    | ends => exact .ends
    | stops => exact .stops

theorem Function.draws_roles (f : Function M.Op M.Ask) (role : Action M.Op → Role) : f.draws.Roles (Point.role role) (At.role role) := fun {p q} (h : Shows p q) => by
  cases h with
  | @value v => cases v <;> rfl
  | stmts | given | ends | stops => rfl

end Tree

end ReactCompiler
