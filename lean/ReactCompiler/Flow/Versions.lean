import ReactCompiler.Flow.Trees

/-!
# A function on its way through all passes

`Version` is what a function was at some point, first as a graph and later as a tree. Whoever runs the passes keeps all versions of a function. `finished` goes through them and sees that each
one does the same as the one before. Then the last one does the same as the first (`Finished.correct`), whatever the passes have done. When one version doesn't pass, the function stays as it
was, and with it all that came with it: a function and those within it are written out together.
-/

namespace ReactCompiler

/-- What a function was at some point, with the name of the pass that made it. `drops` says that the pass can leave out instructions. -/
inductive Version (Op Ask : Type) where
  | graph (pass : String) (drops : Bool) (f : Graph.Function Op Ask)
  | tree (pass : String) (f : Tree.Function Op Ask)

/-- The name of the pass that made it. -/
def Version.pass {Op Ask : Type} : Version Op Ask → String
  | .graph pass .. | .tree pass _ => pass

variable {M : Meaning}

/-- A program of graphs and trees. -/
abbrev Mixed (M : Meaning) : Form M := (Graph.form M).either (Tree.form M)

def Version.body : Version M.Op M.Ask → (Mixed M).Body
  | .graph _ _ f => .inl f
  | .tree _ t => .inr t

/-- Every function does the same as itself. -/
theorem Agrees.refl {N : Known M} : ∀ a : (Mixed M).Body, Agrees N (F := Mixed M) (G := Mixed M) a a
  | .inl f => .itself f.draws.inl f.draws.inl
  | .inr t => .itself t.draws.inr t.draws.inr

section
variable [DecidableEq M.Op] [DecidableEq M.Ask] (N : Known M)

/-- The check says that `w` does the same as `v`, the version before it. -/
def Version.follows (v w : Version M.Op M.Ask) : Bool := match v, w with
  | .graph _ _ f, .graph _ drops g => Graph.agrees N drops f g
  | .graph _ _ f, .tree _ t => Tree.agreesWith N f t
  | .tree _ t, .tree _ u => Tree.agrees N t u
  | .tree .., .graph .. => false

variable {N} in
theorem Version.follows_agrees {v w : Version M.Op M.Ask} (h : v.follows N w = true) : Agrees N (F := Mixed M) (G := Mixed M) v.body w.body := by
  cases v with
  | graph _ _ f => cases w with
    | graph _ drops g =>
      cases Graph.agrees_agrees N drops (show Graph.agrees N drops f g = true from h) with
      | checked ha hb plan h => exact .checked ha.inl hb.inl plan h
      | itself ha hb => exact .itself ha.inl hb.inl
    | tree _ t => cases Tree.agreesWith_agrees N h with
      | checked ha hb plan h => exact .checked ha.inl hb.inr plan h
      | itself ha hb => exact .itself ha.inl hb.inr
  | tree _ t => cases w with
    | graph => cases h
    | tree _ u => exact (Tree.agrees_agrees N h).inl_inr

/-- The last version, when each one does the same as the one before. -/
def Version.last (v : Version M.Op M.Ask) : List (Version M.Op M.Ask) → Option (Version M.Op M.Ask)
  | [] => some v
  | w :: ws => if v.follows N w then w.last ws else none

/-- What comes out of some functions, or nothing when a version of one of them doesn't pass. `P` has the functions as they were, and the versions come after that. -/
def finished (P : Program (Graph.form M)) : List (M.Fn × List (Version M.Op M.Ask)) → Option (List (M.Fn × Version M.Op M.Ask))
  | [] => some []
  | (f, vs) :: fs => match (Version.graph "" false (P f)).last N vs, finished P fs with
    | some v, some out => some ((f, v) :: out)
    | _, _ => none

end

/-- A program with other functions in the place of some. -/
def Program.replaced [DecidableEq M.Fn] (P : Program (Graph.form M)) (out : List (M.Fn × Version M.Op M.Ask)) : Program (Mixed M) := fun f => match out.lookup f with
  | some v => v.body
  | none => .inl (P f)

/-! ## The last one does the same as the first one -/

/-- From one function to another one in some steps, where each does the same as the one before. -/
inductive Line (N : Known M) : Nat → (Mixed M).Body → (Mixed M).Body → Prop where
  | here {n a} : Line N n a a
  | next {n a b c} (h : Agrees N (F := Mixed M) (G := Mixed M) a b) (hs : Line N n b c) : Line N (n + 1) a c

theorem Line.more {N : Known M} {m n : Nat} {a b : (Mixed M).Body} (h : Line N m a b) (hn : m ≤ n) : Line N n a b := by
  induction h generalizing n with
  | here => exact .here
  | next ha _ ih => cases n with
    | zero => omega
    | succ n => exact .next ha (ih (by omega))

theorem Line.none {N : Known M} {a b : (Mixed M).Body} (h : Line N 0 a b) : a = b := by cases h; rfl

/-- The first step, or none. -/
theorem Line.first {N : Known M} {n : Nat} {a c : (Mixed M).Body} (h : Line N (n + 1) a c) : ∃ b, Agrees N (F := Mixed M) (G := Mixed M) a b ∧ Line N n b c := by
  cases h with
  | here => exact ⟨_, .refl _, .here⟩
  | next ha hs => exact ⟨_, ha, hs⟩

/-- All functions of a program take some steps, and there is a number that none of them goes beyond. -/
theorem Correct.of_lines {N : Known M} {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) : ∀ (n : Nat) {P Q : Program (Mixed M)}, (∀ f, Line N n (P f) (Q f)) → Correct mem L P Q
  | 0, P, Q, h => .of_agrees hN (Form.either_maps (Graph.form_maps M) (Tree.form_maps M)) fun f => (h f).none ▸ .refl _
  | n + 1, P, Q, h =>
    (Correct.of_agrees hN (Form.either_maps (Graph.form_maps M) (Tree.form_maps M)) (P := P) (Q := fun f => (h f).first.choose) fun f => (h f).first.choose_spec.1).trans hN.alike
      (.of_lines hN n fun f => (h f).first.choose_spec.2)

section
variable [DecidableEq M.Op] [DecidableEq M.Ask] {N : Known M}

theorem Version.last_line : ∀ {vs : List (Version M.Op M.Ask)} {v w : Version M.Op M.Ask}, v.last N vs = some w → Line N vs.length v.body w.body
  | [], v, w, h => by cases h; exact .here
  | u :: vs, v, w, h => by
    unfold last at h
    split at h
    · rename_i hu; exact .next (follows_agrees hu) (last_line h)
    · cases h

/-- The most steps that one of them takes. -/
def longest : List (M.Fn × List (Version M.Op M.Ask)) → Nat
  | [] => 0
  | (_, vs) :: fs => max vs.length (longest fs)

theorem finished_line [DecidableEq M.Fn] {P : Program (Graph.form M)} : ∀ {fs : List (M.Fn × List (Version M.Op M.Ask))} {out : List (M.Fn × Version M.Op M.Ask)}, finished N P fs = some out →
    ∀ {f w}, out.lookup f = some w → Line N (longest fs) (.inl (P f)) w.body
  | [], out, h, f, w, hw => by cases h; cases hw
  | (g, vs) :: fs, out, h, f, w, hw => by
    unfold finished at h
    split at h
    · rename_i v rest hv hr
      cases h
      rw [List.lookup_cons] at hw
      split at hw
      · rename_i hf
        cases hw
        rw [eq_of_beq hf]
        exact (Version.last_line hv).more (Nat.le_max_left _ _)
      · exact (finished_line hr hw).more (Nat.le_max_right _ _)
    · cases h

/-- spec 002 FR1, spec 001 FR4: whatever versions the passes have made of some functions, the program does the same with those that come out at the end. -/
theorem Finished.correct [DecidableEq M.Fn] {L : Likeness M} {mem : Memory M} (hN : N.Right L mem) {P : Program (Graph.form M)} {fs : List (M.Fn × List (Version M.Op M.Ask))}
    {out : List (M.Fn × Version M.Op M.Ask)} (h : finished N P fs = some out) : Correct mem L P (P.replaced out) := by
  have start : Correct mem L P (F := Graph.form M) (G := Mixed M) fun f => .inl (P f) := .of_agrees hN (Graph.form_maps M) fun f => .itself (P f).draws (P f).draws.inl
  refine start.trans hN.alike (.of_lines hN (longest fs) fun f => ?_)
  unfold Program.replaced
  cases hl : out.lookup f with
  | none => exact .here
  | some w => exact finished_line h hl

end

end ReactCompiler
