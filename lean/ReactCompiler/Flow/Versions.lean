import ReactCompiler.Flow.Apart

/-!
# A function on its way through all passes

`Version` is what a function was at some point, first as a graph and later as a tree. At the end the text that was written from the tree is read, and becomes a graph and a tree again. Whoever
runs the passes keeps all versions of a function, and `finish` goes through them and sees that each one does the same as the one before. What comes out is a `Done`: a graph, and a tree that does
the same. When one version doesn't pass, nothing comes out, and the function stays as it is in the source.

`Done.through` says that what every single step keeps, a whole program keeps on its way through all passes. `Done.correct` is that for what the program does, whatever the passes have done.
-/

namespace ReactCompiler

open Rules (Role)

/-- What a function was at some point, with the name of the pass that made it. `drops` says that the pass can leave out instructions. -/
inductive Version (Op Ask : Type) where
  | graph (pass : String) (drops : Bool) (f : Graph.Function Op Ask)
  | tree (pass : String) (f : Tree.Function Op Ask)
  /-- The graph of the text that was written from the tree before. -/
  | again (f : Graph.Function Op Ask)

/-- The name of the pass that made it. -/
def Version.pass {Op Ask : Type} : Version Op Ask → String
  | .graph pass .. | .tree pass _ => pass
  | .again _ => "the text"

section
variable {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) (role : Action Op → Role)

/-- The check says that `w` does the same as `v`, the version before it, and that the instructions of both are the same for the rules of React. -/
def Version.follows (v w : Version Op Ask) : Bool := match v, w with
  | .graph _ _ f, .graph _ drops g => Graph.agrees N drops f g role
  | .graph _ _ f, .tree _ t => Tree.agreesWith N f t role
  | .tree _ t, .tree _ u => Tree.agrees N t u role
  | .tree _ t, .again g => Tree.agreesApart N t g role
  | .again f, .tree _ t => Tree.agreesWith N f t role
  | _, _ => false

/-- The last version, when each one does the same as the one before, and when it is a tree. -/
def Version.last (v : Version Op Ask) : List (Version Op Ask) → Option (Tree.Function Op Ask)
  | [] => match v with
    | .tree _ t => some t
    | _ => none
  | w :: ws => if v.follows N role w then w.last ws else none

/-- The pass that made the first version that doesn't pass. -/
def Version.refused (v : Version Op Ask) : List (Version Op Ask) → Option String
  | [] => none
  | w :: ws => if v.follows N role w then w.refused ws else some w.pass

end

/-- A function that went through all passes: the graph that it was, the tree that it is now, and all versions between them, each of which does the same as the one before. `role` says what its
instructions are for the rules of React. It's the same for all versions, so it goes by what no pass changes. -/
structure Done {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) where
  graph : Graph.Function Op Ask
  tree : Tree.Function Op Ask
  role : Action Op → Role
  versions : List (Version Op Ask)
  right : (Version.graph "" false graph).last N role versions = some tree

/-- What comes out of a graph and the versions after it, or nothing when one of them doesn't pass. -/
def finish {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) (role : Action Op → Role) (graph : Graph.Function Op Ask) (versions : List (Version Op Ask)) : Option (Done N) :=
  match h : (Version.graph "" false graph).last N role versions with
  | some tree => some { graph, tree, role, versions, right := h }
  | none => none

/-- It begins with this graph. -/
theorem finish_graph {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] {N : Knows Op Ask} {role : Action Op → Role} {graph : Graph.Function Op Ask} {versions : List (Version Op Ask)} {d : Done N}
    (h : finish N role graph versions = some d) : d.graph = graph := by
  unfold finish at h
  split at h <;> cases h
  rfl

variable {M : Meaning}

/-- A program of graphs and trees. -/
abbrev Mixed (M : Meaning) : Form M := (Graph.form M).either (Tree.form M)

def Version.body : Version M.Op M.Ask → (Mixed M).Body
  | .graph _ _ f | .again f => .inl f
  | .tree _ t => .inr t

/-- Every function does the same as itself. -/
theorem Agrees.refl {N : Known M} (role : Action M.Op → Role) : ∀ a : (Mixed M).Body, Agrees N (F := Mixed M) (G := Mixed M) (Tree.mixed role) (Tree.mixed role) a a
  | .inl f => (Graph.agrees_itself N f role).inl_inl
  | .inr t => (Tree.agrees_itself N t role).inr_inr

theorem Version.follows_agrees [DecidableEq M.Op] [DecidableEq M.Ask] {N : Known M} {role : Action M.Op → Role} {v w : Version M.Op M.Ask} (h : v.follows N.toKnows role w = true) :
    Agrees N (F := Mixed M) (G := Mixed M) (Tree.mixed role) (Tree.mixed role) v.body w.body := by
  cases v with
  | graph _ _ f => cases w with
    | graph _ drops g => exact (Graph.agrees_agrees N drops h).inl_inl
    | tree _ t => exact (Tree.agreesWith_agrees N h).inl_inr
    | again => cases h
  | tree _ t => cases w with
    | graph => cases h
    | tree _ u => exact (Tree.agrees_agrees N h).inr_inr
    | again g => exact (Tree.agreesApart_agrees h).inr_inl
  | again f => cases w with
    | tree _ t => exact (Tree.agreesWith_agrees N h).inl_inr
    | _ => cases h

/-! ## All steps of one function -/

/-- From one function to another one in some steps, where each does the same as the one before. -/
inductive Line (N : Known M) (role : Action M.Op → Role) : Nat → (Mixed M).Body → (Mixed M).Body → Prop where
  | here {n a} : Line N role n a a
  | next {n a b c} (h : Agrees N (F := Mixed M) (G := Mixed M) (Tree.mixed role) (Tree.mixed role) a b) (hs : Line N role n b c) : Line N role (n + 1) a c

section
variable {N : Known M} {role : Action M.Op → Role}

theorem Line.more {m n : Nat} {a b : (Mixed M).Body} (h : Line N role m a b) (hn : m ≤ n) : Line N role n a b := by
  induction h generalizing n with
  | here => exact .here
  | next ha _ ih => cases n with
    | zero => omega
    | succ n => exact .next ha (ih (by omega))

theorem Line.none {a b : (Mixed M).Body} (h : Line N role 0 a b) : a = b := by cases h; rfl

/-- The first step, or none. -/
theorem Line.first {n : Nat} {a c : (Mixed M).Body} (h : Line N role (n + 1) a c) :
    ∃ b, Agrees N (F := Mixed M) (G := Mixed M) (Tree.mixed role) (Tree.mixed role) a b ∧ Line N role n b c := by
  cases h with
  | here => exact ⟨_, .refl _ _, .here⟩
  | next ha hs => exact ⟨_, ha, hs⟩

variable [DecidableEq M.Op] [DecidableEq M.Ask]

theorem Version.last_line : ∀ {vs : List (Version M.Op M.Ask)} {v : Version M.Op M.Ask} {t}, v.last N.toKnows role vs = some t → Line N role vs.length v.body (.inr t)
  | [], v, t, h => by
    cases v with
    | tree => cases h; exact .here
    | _ => cases h
  | w :: vs, v, t, h => by
    unfold last at h
    split at h
    · rename_i hw; exact .next (follows_agrees hw) (last_line h)
    · cases h

end

/-! ## Whole programs -/

namespace Done

section
variable {Fn Op Ask : Type} [DecidableEq Fn] [DecidableEq Op] [DecidableEq Ask] {N : Knows Op Ask} (fs : List (Fn × Done N))

/-- The program before the passes. Where there is no function it stops. -/
def before (f : Fn) : Graph.Function Op Ask := match fs.lookup f with
  | some d => d.graph
  | none => { entry := 0, blocks := [] }

/-- The program after them. -/
def after (f : Fn) : Tree.Function Op Ask := match fs.lookup f with
  | some d => d.tree
  | none => { body := [] }

/-- What the instructions of each function are for the rules of React. -/
def roles (f : Fn) : Action Op → Role := match fs.lookup f with
  | some d => d.role
  | none => fun _ => .reads

/-- The most steps that one of them takes. -/
def longest {Fn : Type} : List (Fn × Done N) → Nat
  | [] => 0
  | (_, d) :: fs => max d.versions.length (longest fs)

end

variable [DecidableEq M.Op] [DecidableEq M.Ask] {N : Known M}

/-- Of a function that stops at once nothing is claimed. -/
theorem stops (role : Action M.Op → Role) :
    Agrees N (F := Mixed M) (G := Mixed M) (Tree.mixed role) (Tree.mixed role) (.inl { entry := 0, blocks := [] }) (.inr { body := [] }) := by
  let f : Graph.Function M.Op M.Ask := { entry := 0, blocks := [] }
  let t : Tree.Function M.Op M.Ask := { body := [] }
  let s : Check.State N.Const (Graph.Point M.Op M.Ask) (Tree.Point M.Op M.Ask) := ⟨.lost, ⟨.stmts [], []⟩, {}⟩
  refine Agrees.inl_inr (.checked f.draws t.draws (f.draws_roles role) (t.draws_roles role) { unset := [], unset' := [], entries := #[s], next := fun _ _ _ => .left, fuel := 1 } ?_)
  have h₀ : f.chart.start = ⟨[], .lost⟩ := rfl
  have h₁ : t.chart.start = ⟨[], ⟨.stmts [], []⟩⟩ := rfl
  have h₂ : f.chart.params = [] := rfl
  have h₃ : t.chart.params = [] := rfl
  simp only [Plan.holds, h₀, h₁, h₂, h₃]
  have hi (F : Check.Facts N.Const) : F.implies {} = true := by
    have he : ({} : Std.TreeMap Nat (Check.Class N.Const)).toList = [] := rfl
    simp only [Check.Facts.implies, he, List.all_nil, Bool.and_self]
  simp [s, Check.State.follow, hi, Check.check, Graph.Function.chart]

theorem all_lines [DecidableEq M.Fn] (fs : List (M.Fn × Done N.toKnows)) (f : M.Fn) : Line N (roles fs f) (longest fs + 1) (.inl (before fs f)) (.inr (after fs f)) := by
  unfold before after roles
  induction fs with
  | nil => exact .next (stops _) .here
  | cons p fs ih =>
    obtain ⟨g, d⟩ := p
    simp only [List.lookup_cons]
    by_cases hg : f = g
    · subst hg
      simp only [BEq.rfl]
      exact (Version.last_line d.right).more (by simp only [longest]; omega)
    · rw [beq_eq_false_iff_ne.mpr hg]
      exact ih.more (by simp only [longest]; omega)

/-- Whatever each step of a program keeps, it keeps on its way through all passes. -/
theorem through [DecidableEq M.Fn] {Φ : ∀ {F : Form M}, Program F → (M.Fn → F.Place → Role) → Prop}
    (step : ∀ {F G : Form M} {P : Program F} {Q : Program G} {r : M.Fn → F.Place → Role} {r' : M.Fn → G.Place → Role}, F.Maps → (∀ f, Agrees N (r f) (r' f) (P f) (Q f)) → Φ P r → Φ Q r')
    (fs : List (M.Fn × Done N.toKnows)) (h : Φ (F := Graph.form M) (before fs) fun f => Graph.At.role (roles fs f)) : Φ (F := Tree.form M) (after fs) fun f => Tree.At.role (roles fs f) := by
  have maps := Form.either_maps (Graph.form_maps M) (Tree.form_maps M)
  have along : ∀ (n : Nat) {P Q : Program (Mixed M)} {role : M.Fn → Action M.Op → Role}, (∀ f, Line N (role f) n (P f) (Q f)) → Φ P (fun f => Tree.mixed (role f)) →
      Φ Q fun f => Tree.mixed (role f) := by
    intro n
    induction n with
    | zero => exact fun {P Q role} h hP => (funext fun f => (h f).none) ▸ hP
    | succ n ih => exact fun {P Q role} h hP => ih (fun f => (h f).first.choose_spec.2) (step maps (fun f => (h f).first.choose_spec.1) hP)
  have first : Φ (F := Mixed M) (fun f => .inl (before fs f)) fun f => Tree.mixed (roles fs f) :=
    step (r := fun f => Graph.At.role (roles fs f)) (Graph.form_maps M) (fun f => .itself (before fs f).draws (before fs f).draws.inl ((before fs f).draws_roles (roles fs f))
      (Chart.Draws.inl_roles ((before fs f).draws_roles (roles fs f)))) h
  have last : Φ (F := Mixed M) (fun f => .inr (after fs f)) fun f => Tree.mixed (roles fs f) := along _ (all_lines fs) first
  exact step (r' := fun f => Tree.At.role (roles fs f)) maps (fun f => .itself (after fs f).draws.inr (after fs f).draws (Chart.Draws.inr_roles ((after fs f).draws_roles (roles fs f)))
    ((after fs f).draws_roles (roles fs f))) last

/-- spec 002 FR1, spec 001 FR4: whatever the passes have done, the program does the same after them. -/
theorem correct [DecidableEq M.Fn] {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) (fs : List (M.Fn × Done N.toKnows)) :
    Correct mem L (F := Graph.form M) (G := Tree.form M) (before fs) (after fs) :=
  through (Φ := fun Q _ => Correct mem L (F := Graph.form M) (before fs) Q) (fun hF h hP => hP.trans hN.alike (.of_agrees hN hF h)) fs
    (.of_agrees hN (Graph.form_maps M) (role := fun _ => Graph.At.role fun _ => .computes) (role' := fun _ => Graph.At.role fun _ => .computes) fun f => Graph.agrees_itself N (before fs f) _)

end Done

end ReactCompiler
