import ReactCompiler.Blocks.Places

/-!
# Parts of a tree

What a run of a tree does with the code that is left: it only gets less. So a block that is in no loop runs at most once in a call (`turn_blocks`), and a variable that the code
doesn't write keeps its value (`turn_writes`). And a piece of code goes on alike whatever comes after it, until it is left (`turn_under`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {Op Ask : Type}

/-! ## Whatever comes after it -/

/-- The same place with more around it. -/
def under (t : List (Frame M.Op M.Ask)) : At M → At M
  | .inside now around vars => .inside now (around ++ t) vars
  | p => p

/-- The function has come to its end, or to where nothing is known. -/
def Over : At M → Prop
  | .inside _ _ _ => False
  | _ => True

/-- With `t` after the code that is left, a step that stays in this code is the same. One that leaves it goes on with what `t` says. -/
inductive Out (t : List (Frame M.Op M.Ask)) : At M → At M → Prop where
  | inside {now around vars} : Out t (.inside now around vars) (.inside now (around ++ t) vars)
  | stops {p} (h : Over p) : Out t p .stops
  | ends {p e} (h : Over p) : Out t p (.ends e)
  | done {p v} (h : Over p) : Out t p (done v t)
  | give {p a v short} (h : Over p) : Out t p (give short a v t)
  | throws {p a v} (h : Over p) : Out t p (throws a v t)
  | breaks {p l v} (h : Over p) : Out t p (breaks l v t)
  | continues {p l v} (h : Over p) : Out t p (continues l v t)

section
variable (t : List (Frame M.Op M.Ask))

theorem again_out (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (v : Vars M) : Out t (l.again around v) (l.again (around ++ t) v) := by
  unfold Loop.again
  split <;> exact .inside

theorem done_out (around : List (Frame M.Op M.Ask)) (v : Vars M) : Out t (done v around) (done v (around ++ t)) := by
  induction around with
  | nil => exact .done trivial
  | cons f around ih =>
    cases f with
    | stmts rest => exact .inside
    | body l => exact again_out t l around v
    | label _ | switch | «try» _ _ => exact ih
    | scope s =>
      simp only [List.cons_append, done]
      split
      · exact ih
      · split
        · exact .stops trivial
        · split
          · split
            · exact .ends trivial
            · exact .stops trivial
          · exact ih
    | _ => exact .stops trivial

theorem give_out (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : M.Value) (short : Bool) : Out t (give short a v around) (give short a v (around ++ t)) := by
  induction around generalizing v a short with
  | nil => exact .give trivial
  | cons f around ih =>
    cases f with
    | assign x rest | before x rest u | conditional ask yes no | init l | update l => exact .inside
    | logical ask right =>
      simp only [List.cons_append, give]
      split
      · exact ih v a false
      · exact .inside
    | optional ask x rest =>
      simp only [List.cons_append, give]
      split
      · exact ih v a true
      · split
        · exact .inside
        · exact ih _ _ true
    | test l =>
      simp only [List.cons_append, give]
      split
      · exact .inside
      · exact done_out t around v
    | _ => exact .stops trivial

theorem throws_out (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : M.Value) : Out t (throws a v around) (throws a v (around ++ t)) := by
  induction around with
  | nil => exact .throws trivial
  | cons f around ih =>
    cases f with
    | «try» x handler => exact .inside
    | _ => exact ih

theorem breaks_out (label : Option Nat) (around : List (Frame M.Op M.Ask)) (v : Vars M) : Out t (breaks label v around) (breaks label v (around ++ t)) := by
  induction around with
  | nil => exact .breaks trivial
  | cons f around ih =>
    cases f with
    | label l | switch | body l =>
      simp only [List.cons_append, breaks]
      split
      · exact done_out t around v
      · exact ih
    | _ => exact ih

theorem continues_out (label : Option Nat) (around : List (Frame M.Op M.Ask)) (v : Vars M) : Out t (continues label v around) (continues label v (around ++ t)) := by
  induction around with
  | nil => exact .continues trivial
  | cons f around ih =>
    cases f with
    | body l =>
      simp only [List.cons_append, continues]
      split
      · exact again_out t l around v
      · exact ih
    | _ => exact ih

theorem labeled_append (label : Option Label) (around : List (Frame M.Op M.Ask)) : labeled label (around ++ t) = labeled label around ++ t := by
  unfold labeled
  split <;> rfl

/-- What a turn of some code comes to with `t` after it. -/
inductive TurnOut : Turn M (At M) → Turn M (At M) → Prop where
  | goes {p q} (h : Out t p q) : TurnOut (.goes p) (.goes q)
  | runs {op vs} : TurnOut (.runs op vs) (.runs op vs)
  | ends {e} : TurnOut (.ends e) (.ends e)
  | stops : TurnOut .stops .stops

theorem terminal_out (label : Option Label) (around : List (Frame M.Op M.Ask)) (u : Terminal M.Op M.Ask) (v : Vars M) :
    TurnOut t (u.turn label around v) (u.turn label (around ++ t) v) := by
  cases u with
  | «break» l how => cases how with
    | implicit => exact .goes (done_out t around v)
    | labeled | unlabeled => exact .goes (breaks_out t _ around v)
  | «continue» l how => cases how with
    | implicit => exact .goes (done_out t around v)
    | labeled | unlabeled => exact .goes (continues_out t _ around v)
  | «return» x =>
    simp only [Terminal.turn]
    split
    · exact .ends
    · exact .stops
  | throw x =>
    simp only [Terminal.turn]
    split
    · exact .goes (throws_out t around v _)
    · exact .stops
  | switch ask x cases =>
    simp only [Terminal.turn]
    split
    · rw [labeled_append]; exact .goes .inside
    · exact .stops
  | «if» ask x yes no =>
    simp only [Terminal.turn]
    split
    · rw [labeled_append]; exact .goes .inside
    · exact .stops
  | label b => simp only [Terminal.turn, labeled_append]; exact .goes .inside
  | «try» b x handler => simp only [Terminal.turn, labeled_append]; exact .goes .inside
  | doWhile | «while» | «for» | forOf | forIn => exact .goes .inside

theorem turn_out {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} :
    TurnOut t (turn (.inside now around v)) (turn (.inside now (around ++ t) v)) := by
  cases now with
  | stmts ss => cases ss with
    | nil => exact .goes (done_out t around v)
    | cons s rest => cases s with
      | terminal u label id loc => exact terminal_out t label (.stmts rest :: around) u v
      | _ => exact .goes .inside
  | value u => cases u with
    | action a =>
      simp only [turn]
      split
      · exact .goes (give_out t around _ _ false)
      · exact .runs
      · exact .stops
    | sequence is u => cases is <;> exact .goes .inside
    | _ => exact .goes .inside

theorem after_out {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} (e : End M.Value) :
    Out t (after (.inside now around v) e) (after (.inside now (around ++ t) v) e) := by
  cases now with
  | stmts => cases e <;> exact .stops trivial
  | value u => cases u with
    | action a => cases e with
      | value => exact give_out t around _ _ false
      | thrown => exact throws_out t around v _
    | _ => cases e <;> exact .stops trivial

end

/-- A piece of code goes on alike whatever comes after it, as long as it isn't left. -/
theorem turn_under {t : List (Frame M.Op M.Ask)} {now now' : Tree.Now M.Op M.Ask} {around around' : List (Frame M.Op M.Ask)} {v v' : Vars M}
    (h : turn (.inside now around v) = .goes (.inside now' around' v')) : turn (.inside now (around ++ t) v) = .goes (.inside now' (around' ++ t) v') := by
  have := turn_out t (now := now) (around := around) (v := v)
  rw [h] at this
  generalize turn (.inside now (around ++ t) v) = x at this ⊢
  cases this with
  | goes h => cases h with
    | inside => rfl
    | _ h => cases h

theorem runs_under {t : List (Frame M.Op M.Ask)} {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} {op : M.Op} {vs : List M.Value}
    (h : turn (.inside now around v) = .runs op vs) : turn (.inside now (around ++ t) v) = .runs op vs := by
  have := turn_out t (now := now) (around := around) (v := v)
  rw [h] at this
  generalize turn (.inside now (around ++ t) v) = x at this ⊢
  cases this; rfl

@[simp] theorem under_inside (t : List (Frame M.Op M.Ask)) (now : Tree.Now M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (v : Vars M) :
    under t (.inside now around v) = .inside now (around ++ t) v := rfl

theorem after_under {t : List (Frame M.Op M.Ask)} {now now' : Tree.Now M.Op M.Ask} {around around' : List (Frame M.Op M.Ask)} {v v' : Vars M} {e : End M.Value}
    (h : after (.inside now around v) e = .inside now' around' v') : after (.inside now (around ++ t) v) e = .inside now' (around' ++ t) v' := by
  have := after_out t (now := now) (around := around) (v := v) e
  rw [h] at this
  generalize after (.inside now (around ++ t) v) e = x at this ⊢
  cases this with
  | inside => rfl
  | _ h => cases h

/-! ## The blocks that are left -/

mutual
/-- The blocks in some code, each with its body, also those within others. -/
def stmtBlocks : Stmt Op Ask → List (Scope Ask × List (Stmt Op Ask))
  | .instr _ => []
  | .terminal t _ _ _ => terminalBlocks t
  | .scope s body => (s, body) :: stmtsBlocks body
  | .prunedScope _ body => stmtsBlocks body
def stmtsBlocks : List (Stmt Op Ask) → List (Scope Ask × List (Stmt Op Ask))
  | [] => []
  | s :: ss => stmtBlocks s ++ stmtsBlocks ss
def terminalBlocks : Terminal Op Ask → List (Scope Ask × List (Stmt Op Ask))
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cases => casesBlocks cases
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b | .label b => stmtsBlocks b
  | .if _ _ y n => stmtsBlocks y ++ match n with | some n => stmtsBlocks n | none => []
  | .try b _ h => stmtsBlocks b ++ stmtsBlocks h
def casesBlocks : List (Case Op Ask) → List (Scope Ask × List (Stmt Op Ask))
  | [] => []
  | ⟨_, b⟩ :: cs => stmtsBlocks b ++ casesBlocks cs
end

mutual
/-- No block is in a loop or in another block. -/
def stmtFlat : Stmt Op Ask → Bool
  | .instr _ => true
  | .terminal t _ _ _ => terminalFlat t
  | .scope _ body => (stmtsBlocks body).isEmpty && stmtsFlat body
  | .prunedScope _ body => stmtsFlat body
def stmtsFlat : List (Stmt Op Ask) → Bool
  | [] => true
  | s :: ss => stmtFlat s && stmtsFlat ss
def terminalFlat : Terminal Op Ask → Bool
  | .break _ _ | .continue _ _ | .return _ | .throw _ => true
  | .switch _ _ cases => casesFlat cases
  | .doWhile b _ _ | .while _ _ b | .for _ _ _ _ b | .forOf _ _ _ b | .forIn _ _ b => (stmtsBlocks b).isEmpty && stmtsFlat b
  | .label b => stmtsFlat b
  | .if _ _ y n => stmtsFlat y && match n with | some n => stmtsFlat n | none => true
  | .try b _ h => stmtsFlat b && stmtsFlat h
def casesFlat : List (Case Op Ask) → Bool
  | [] => true
  | ⟨_, b⟩ :: cs => stmtsFlat b && casesFlat cs
end

def frameBlocks : Frame Op Ask → List (Scope Ask × List (Stmt Op Ask))
  | .stmts rest | .assign _ rest => stmtsBlocks rest
  | .try _ h => stmtsBlocks h
  | .init l | .test l | .body l | .update l => stmtsBlocks l.body
  | _ => []

def framesBlocks : List (Frame Op Ask) → List (Scope Ask × List (Stmt Op Ask))
  | [] => []
  | f :: fs => frameBlocks f ++ framesBlocks fs

def frameFlat : Frame Op Ask → Bool
  | .stmts rest | .assign _ rest => stmtsFlat rest
  | .try _ h => stmtsFlat h
  | .init l | .test l | .body l | .update l => (stmtsBlocks l.body).isEmpty && stmtsFlat l.body
  | _ => true

def framesFlat (fs : List (Frame Op Ask)) : Bool := fs.all frameFlat

def nowBlocks : Tree.Now Op Ask → List (Scope Ask × List (Stmt Op Ask))
  | .stmts rest => stmtsBlocks rest
  | .value _ => []

def nowFlat : Tree.Now Op Ask → Bool
  | .stmts rest => stmtsFlat rest
  | .value _ => true

/-- The blocks that the function is in. -/
def openBlocks (fs : List (Frame Op Ask)) : List (Scope Ask) := fs.filterMap fun | .scope s => some s | _ => none

/-! ## The variables that code writes -/

def placeList : Option Place → List Nat
  | some x => [x.decl]
  | none => []

def actionWrites : Action Op → List Nat
  | .load _ => []
  | .store _ x _ | .declare _ x => [x.decl]
  | .op _ _ _ targets => targets.map Place.decl

mutual
def valueWrites : Value Op Ask → List Nat
  | .action a => actionWrites a
  | .logical _ l r => valueWrites l ++ valueWrites r
  | .conditional _ t y n => valueWrites t ++ (valueWrites y ++ valueWrites n)
  | .sequence is v => instrsWrites is ++ valueWrites v
  | .optional _ _ o r => instrWrites o ++ valueWrites r
def instrWrites : Instr Op Ask → List Nat
  | ⟨_, x, v, _⟩ => placeList x ++ valueWrites v
def instrsWrites : List (Instr Op Ask) → List Nat
  | [] => []
  | i :: is => instrWrites i ++ instrsWrites is
end

mutual
def stmtWrites : Stmt Op Ask → List Nat
  | .instr i => instrWrites i
  | .terminal t _ _ _ => terminalWrites t
  | .scope _ body | .prunedScope _ body => stmtsWrites body
def stmtsWrites : List (Stmt Op Ask) → List Nat
  | [] => []
  | s :: ss => stmtWrites s ++ stmtsWrites ss
def terminalWrites : Terminal Op Ask → List Nat
  | .break _ _ | .continue _ _ | .return _ | .throw _ => []
  | .switch _ _ cases => casesWrites cases
  | .doWhile b _ t => stmtsWrites b ++ valueWrites t
  | .while _ t b => valueWrites t ++ stmtsWrites b
  | .for i _ t u b => valueWrites i ++ (valueWrites t ++ ((match u with | some u => valueWrites u | none => []) ++ stmtsWrites b))
  | .forOf i _ t b => valueWrites i ++ (valueWrites t ++ stmtsWrites b)
  | .forIn _ i b => valueWrites i ++ stmtsWrites b
  | .if _ _ y n => stmtsWrites y ++ match n with | some n => stmtsWrites n | none => []
  | .label b => stmtsWrites b
  | .try b x h => stmtsWrites b ++ (placeList x ++ stmtsWrites h)
def casesWrites : List (Case Op Ask) → List Nat
  | [] => []
  | ⟨_, b⟩ :: cs => stmtsWrites b ++ casesWrites cs
end

def loopWrites (l : Loop Op Ask) : List Nat := valueWrites l.test ++ ((match l.update with | some u => valueWrites u | none => []) ++ stmtsWrites l.body)

def frameWrites : Frame Op Ask → List Nat
  | .stmts rest => stmtsWrites rest
  | .assign x rest => placeList x ++ stmtsWrites rest
  | .before x rest v => placeList x ++ (instrsWrites rest ++ valueWrites v)
  | .logical _ r => valueWrites r
  | .conditional _ y n => valueWrites y ++ valueWrites n
  | .optional _ x r => placeList x ++ valueWrites r
  | .init l | .test l | .body l | .update l => loopWrites l
  | .label _ | .switch | .scope _ => []
  | .try x h => placeList x ++ stmtsWrites h

def framesWrites : List (Frame Op Ask) → List Nat
  | [] => []
  | f :: fs => frameWrites f ++ framesWrites fs

def nowWrites : Tree.Now Op Ask → List Nat
  | .stmts rest => stmtsWrites rest
  | .value v => valueWrites v

/-! ## Less is left -/

/-- What is left at `p`: no other blocks than these, at most these are open, no other variables are written than these, and the others have the values that they had. -/
def Less (bs : List (Scope M.Ask × List (Stmt M.Op M.Ask))) (os : List (Scope M.Ask)) (W : List Nat) (v₀ : Vars M) : At M → Prop
  | .inside now around v => (nowBlocks now ++ framesBlocks around).Sublist bs ∧ (nowFlat now = true ∧ framesFlat around = true) ∧ (openBlocks around).Sublist os ∧
      (∀ x ∈ nowWrites now ++ framesWrites around, x ∈ W) ∧ ∀ x, x ∉ W → v x = v₀ x
  | _ => True

theorem Less.mono {bs bs' : List (Scope M.Ask × List (Stmt M.Op M.Ask))} {os os' : List (Scope M.Ask)} {W W' : List Nat} {v₀ : Vars M} {p : At M} (h : Less bs os W v₀ p)
    (hb : bs.Sublist bs') (ho : os.Sublist os') (hw : ∀ x ∈ W, x ∈ W') : Less bs' os' W' v₀ p := by
  cases p with
  | inside => exact ⟨h.1.trans hb, h.2.1, h.2.2.1.trans ho, fun x hx => hw x (h.2.2.2.1 x hx), fun x hx => h.2.2.2.2 x fun h => hx (hw x h)⟩
  | _ => trivial

/-- What is left when `around` goes on. -/
abbrev LessOf (around : List (Frame M.Op M.Ask)) : Vars M → At M → Prop := Less (framesBlocks around) (openBlocks around) (framesWrites around)

theorem LessOf.cons {f : Frame M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} {p : At M} (h : LessOf around v p) : LessOf (f :: around) v p :=
  h.mono (List.sublist_append_right _ _) (by cases f <;> first | exact List.Sublist.refl _ | exact List.sublist_cons_self _ _) fun _ hx => List.mem_append_right _ hx

theorem framesFlat_cons {f : Frame M.Op M.Ask} {around : List (Frame M.Op M.Ask)} : framesFlat (f :: around) = true ↔ frameFlat f = true ∧ framesFlat around = true := by
  simp only [framesFlat, List.all_cons, Bool.and_eq_true]

theorem write_other {v : Vars M} {x : Option Place} {a : M.Value} {y : Nat} (h : y ∉ placeList x) : Tree.write v x a y = v y := by
  cases x with
  | none => rfl
  | some x => simp only [placeList, List.mem_singleton] at h; exact ite_eq_right h

theorem again_less (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (v : Vars M) (hl : (stmtsBlocks l.body).isEmpty = true ∧ stmtsFlat l.body = true)
    (ha : framesFlat around = true) : Less (framesBlocks around) (openBlocks around) (loopWrites l ++ framesWrites around) v (l.again around v) := by
  have hb : stmtsBlocks l.body = [] := List.isEmpty_iff.1 hl.1
  unfold Loop.again
  split
  · next u hu =>
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hl.1, hl.2], ha⟩⟩, .refl _, fun x hx => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, hu, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inr (.inl hx))
    · exact .inl hx
    · exact .inr hx
  · next hu =>
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hl.1, hl.2], ha⟩⟩, .refl _, fun x hx => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl hx
    · exact .inr hx

theorem done_less (around : List (Frame M.Op M.Ask)) (v : Vars M) (ha : framesFlat around = true) : LessOf around v (done v around) := by
  induction around with
  | nil => trivial
  | cons f around ih =>
    have hf := (framesFlat_cons.1 ha).1
    replace ha := (framesFlat_cons.1 ha).2
    have rest := (ih ha).cons (f := f)
    cases f with
    | stmts rest => exact ⟨.refl _, ⟨hf, ha⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩
    | body l =>
      simp only [frameFlat, Bool.and_eq_true] at hf
      exact (again_less l around v hf ha).mono (List.sublist_append_right _ _) (.refl _) fun _ hx => hx
    | label _ | switch | «try» _ _ => exact rest
    | scope s =>
      unfold done
      split
      · exact rest
      · split
        · trivial
        · split
          · split <;> trivial
          · exact rest
    | _ => trivial

theorem give_less (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : M.Value) (short : Bool) (ha : framesFlat around = true) : LessOf around v (give short a v around) := by
  induction around generalizing v a short with
  | nil => trivial
  | cons f around ih =>
    have hf := (framesFlat_cons.1 ha).1
    replace ha := (framesFlat_cons.1 ha).2
    cases f with
    | assign x rest =>
      refine ⟨.refl _, ⟨hf, ha⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
      · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
      · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | before x rest u =>
      refine ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
      · simp only [framesWrites, frameWrites, nowWrites, valueWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
      · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | logical ask right =>
      unfold give
      split
      · exact (ih v a false ha).cons
      · exact ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩
    | conditional ask yes no =>
      refine ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢
      split at hy
      · exact hy.imp_left .inl
      · exact hy.imp_left .inr
    | optional ask x rest =>
      have after {p : At M} (h : LessOf around (Tree.write v x a) p) : LessOf (.optional ask x rest :: around) v p := by
        have h := h.cons (f := .optional ask x rest)
        cases p with
        | inside =>
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy => (h.2.2.2.2 y hy).trans (write_other fun h => hy ?_)⟩
          simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
        | _ => trivial
      unfold give
      split
      · exact (ih v a true ha).cons
      · split
        · refine ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
          · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
          · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
        · exact after (ih _ _ true ha)
    | init l | update l =>
      refine ⟨by exact .refl _, ⟨rfl, framesFlat_cons.2 ⟨hf, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simp only [framesWrites, frameWrites, loopWrites, nowWrites, List.mem_append] at hy ⊢
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl hy
      · exact .inr hy
    | test l =>
      simp only [frameFlat, Bool.and_eq_true] at hf
      have hb : stmtsBlocks l.body = [] := List.isEmpty_iff.1 hf.1
      unfold give
      split
      · refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨hf.2, framesFlat_cons.2 ⟨by simp [frameFlat, hf.1, hf.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
        simp only [framesWrites, frameWrites, loopWrites, nowWrites, List.mem_append] at hy ⊢
        rcases hy with hy | hy | hy
        · exact .inl (.inr (.inr hy))
        · exact .inl hy
        · exact .inr hy
      · exact (done_less around v ha).cons
    | _ => trivial

theorem throws_less (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : M.Value) (ha : framesFlat around = true) : LessOf around v (throws a v around) := by
  induction around with
  | nil => trivial
  | cons f around ih =>
    have hf := (framesFlat_cons.1 ha).1
    replace ha := (framesFlat_cons.1 ha).2
    cases f with
    | «try» x handler =>
      refine ⟨.refl _, ⟨hf, ha⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
      · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
      · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | _ => exact (ih ha).cons

theorem breaks_less (label : Option Nat) (around : List (Frame M.Op M.Ask)) (v : Vars M) (ha : framesFlat around = true) : LessOf around v (breaks label v around) := by
  induction around with
  | nil => trivial
  | cons f around ih =>
    replace ha := (framesFlat_cons.1 ha).2
    cases f with
    | label l | switch | body l =>
      unfold breaks
      split
      · exact (done_less around v ha).cons
      · exact (ih ha).cons
    | _ => exact (ih ha).cons

theorem continues_less (label : Option Nat) (around : List (Frame M.Op M.Ask)) (v : Vars M) (ha : framesFlat around = true) : LessOf around v (continues label v around) := by
  induction around with
  | nil => trivial
  | cons f around ih =>
    have hf := (framesFlat_cons.1 ha).1
    replace ha := (framesFlat_cons.1 ha).2
    cases f with
    | body l =>
      simp only [frameFlat, Bool.and_eq_true] at hf
      unfold continues
      split
      · exact (again_less l around v hf ha).mono (List.sublist_append_right _ _) (.refl _) fun _ hx => hx
      · exact (ih ha).cons
    | _ => exact (ih ha).cons

theorem stmtsBlocks_append (xs ys : List (Stmt Op Ask)) : stmtsBlocks (xs ++ ys) = stmtsBlocks xs ++ stmtsBlocks ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stmtsBlocks, ih, List.append_assoc]

theorem stmtsWrites_append (xs ys : List (Stmt Op Ask)) : stmtsWrites (xs ++ ys) = stmtsWrites xs ++ stmtsWrites ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stmtsWrites, ih, List.append_assoc]

theorem stmtsFlat_append (xs ys : List (Stmt Op Ask)) : stmtsFlat (xs ++ ys) = (stmtsFlat xs && stmtsFlat ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stmtsFlat, ih, Bool.and_assoc]

theorem cases_blocks (cases : List (Case Op Ask)) : stmtsBlocks (cases.flatMap Case.body) = casesBlocks cases := by
  induction cases with
  | nil => rfl
  | cons c cases ih => obtain ⟨t, b⟩ := c; simp only [List.flatMap_cons, stmtsBlocks_append, casesBlocks, ih]

theorem cases_writes (cases : List (Case Op Ask)) : stmtsWrites (cases.flatMap Case.body) = casesWrites cases := by
  induction cases with
  | nil => rfl
  | cons c cases ih => obtain ⟨t, b⟩ := c; simp only [List.flatMap_cons, stmtsWrites_append, casesWrites, ih]

theorem cases_flat (cases : List (Case Op Ask)) : stmtsFlat (cases.flatMap Case.body) = casesFlat cases := by
  induction cases with
  | nil => rfl
  | cons c cases ih => obtain ⟨t, b⟩ := c; simp only [List.flatMap_cons, stmtsFlat_append, casesFlat, ih]

/-- What a `switch` goes on with is a part of it. -/
theorem pick_part (v : Vars M) (ask : M.Ask) (a : M.Value) (cases : List (Case M.Op M.Ask)) (otherwise body : List (Stmt M.Op M.Ask))
    (h : pick v ask a otherwise cases = some body) : body = otherwise ∨
      (stmtsBlocks body).Sublist (casesBlocks cases) ∧ (casesFlat cases = true → stmtsFlat body = true) ∧ ∀ x ∈ stmtsWrites body, x ∈ casesWrites cases := by
  have all (t : Option Place) (b : List (Stmt M.Op M.Ask)) (cases : List (Case M.Op M.Ask)) : (stmtsBlocks (b ++ cases.flatMap Case.body)).Sublist (casesBlocks (⟨t, b⟩ :: cases)) ∧
      (casesFlat (⟨t, b⟩ :: cases) = true → stmtsFlat (b ++ cases.flatMap Case.body) = true) ∧
      ∀ x ∈ stmtsWrites (b ++ cases.flatMap Case.body), x ∈ casesWrites (⟨t, b⟩ :: cases) := by
    rw [stmtsBlocks_append, cases_blocks, stmtsFlat_append, cases_flat, stmtsWrites_append, cases_writes]
    exact ⟨.refl _, id, fun _ h => h⟩
  induction cases generalizing otherwise with
  | nil => cases h; exact .inl rfl
  | cons c cases ih =>
    obtain ⟨t, b⟩ := c
    have more {body : List (Stmt M.Op M.Ask)} (h : (stmtsBlocks body).Sublist (casesBlocks cases) ∧ (casesFlat cases = true → stmtsFlat body = true) ∧
        ∀ x ∈ stmtsWrites body, x ∈ casesWrites cases) : (stmtsBlocks body).Sublist (casesBlocks (⟨t, b⟩ :: cases)) ∧
          (casesFlat (⟨t, b⟩ :: cases) = true → stmtsFlat body = true) ∧ ∀ x ∈ stmtsWrites body, x ∈ casesWrites (⟨t, b⟩ :: cases) := by
      refine ⟨h.1.trans (List.sublist_append_right _ _), fun hf => h.2.1 ?_, fun x hx => List.mem_append_right _ (h.2.2 x hx)⟩
      simp only [casesFlat, Bool.and_eq_true] at hf
      exact hf.2
    cases t with
    | none =>
      rcases ih _ h with rfl | h
      · exact .inr (all none b cases)
      · exact .inr (more h)
    | some x =>
      unfold pick at h
      cases hx : v x.decl with
      | none => rw [hx] at h; cases h
      | some w =>
        simp only [hx, Option.bind_some] at h
        split at h
        · cases h; exact .inr (all (some x) b cases)
        · exact (ih _ h).imp_right more

theorem labeled_blocks (l : Option Label) (around : List (Frame M.Op M.Ask)) : framesBlocks (labeled l around) = framesBlocks around ∧
    framesFlat (labeled l around) = framesFlat around ∧ openBlocks (labeled l around) = openBlocks around ∧ framesWrites (labeled l around) = framesWrites around := by
  unfold labeled
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem terminal_less (label : Option Label) (around : List (Frame M.Op M.Ask)) (u : Terminal M.Op M.Ask) (v : Vars M) (hu : terminalFlat u = true)
    (ha : framesFlat around = true) {p : At M} (h : u.turn label around v = .goes p) :
    Less (terminalBlocks u ++ framesBlocks around) (openBlocks around) (terminalWrites u ++ framesWrites around) v p := by
  obtain ⟨hl₁, hl₂, hl₃, hl₄⟩ := labeled_blocks label around
  have frames {p : At M} (h : LessOf around v p) : Less (terminalBlocks u ++ framesBlocks around) (openBlocks around) (terminalWrites u ++ framesWrites around) v p :=
    h.mono (List.sublist_append_right _ _) (.refl _) fun _ hx => List.mem_append_right _ hx
  cases u with
  | «break» l how => cases how with
    | implicit => cases h; exact frames (done_less around v ha)
    | labeled | unlabeled => cases h; exact frames (breaks_less _ around v ha)
  | «continue» l how => cases how with
    | implicit => cases h; exact frames (done_less around v ha)
    | labeled | unlabeled => cases h; exact frames (continues_less _ around v ha)
  | «return» x =>
    simp only [Terminal.turn] at h
    split at h <;> cases h
  | throw x =>
    simp only [Terminal.turn] at h
    split at h
    · cases h; exact frames (throws_less around v _ ha)
    · cases h
  | switch ask x cases =>
    simp only [Terminal.turn] at h
    split at h
    · next body hp =>
      cases h
      obtain ⟨a, _, hp⟩ := Option.bind_eq_some_iff.1 hp
      have hpart : (stmtsBlocks body).Sublist (casesBlocks cases) ∧ stmtsFlat body = true ∧ ∀ x ∈ stmtsWrites body, x ∈ casesWrites cases := by
        rcases pick_part v ask a cases [] body hp with rfl | ⟨h₁, h₂, h₃⟩
        · exact ⟨List.nil_sublist _, rfl, fun _ hx => by cases hx⟩
        · exact ⟨h₁, h₂ hu, h₃⟩
      refine ⟨?_, ⟨hpart.2.1, framesFlat_cons.2 ⟨rfl, hl₂.trans ha⟩⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
      · simp only [nowBlocks, framesBlocks, frameBlocks, hl₁, List.nil_append, terminalBlocks]
        exact hpart.1.append (.refl _)
      · show (openBlocks (labeled label around)).Sublist _; rw [hl₃]; exact .refl _
      · simp only [nowWrites, framesWrites, frameWrites, hl₄, List.nil_append, List.mem_append, terminalWrites] at hy ⊢
        exact hy.imp_left (hpart.2.2 y)
    · cases h
  | doWhile b ask t =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    have hb : stmtsBlocks b = [] := List.isEmpty_iff.1 hu.1
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨hu.2, framesFlat_cons.2 ⟨by simp [frameFlat, hu.1, hu.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, terminalWrites, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inl (.inl hy)
    · exact .inr hy
  | «while» ask t b =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    have hb : stmtsBlocks b = [] := List.isEmpty_iff.1 hu.1
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hu.1, hu.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, terminalWrites, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «for» i ask t u b =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    have hb : stmtsBlocks b = [] := List.isEmpty_iff.1 hu.1
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hu.1, hu.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, terminalWrites, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr (.inl hy)))
    · exact .inl (.inr (.inr (.inr hy)))
    · exact .inr hy
  | forOf i ask t b =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    have hb : stmtsBlocks b = [] := List.isEmpty_iff.1 hu.1
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hu.1, hu.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, terminalWrites, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr hy))
    · exact .inr hy
  | forIn ask i b =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    have hb : stmtsBlocks b = [] := List.isEmpty_iff.1 hu.1
    refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hu.1, hu.2], ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, terminalWrites, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «if» ask x yes no =>
    simp only [Terminal.turn] at h
    split at h
    · cases h
      have hb : terminalBlocks (Terminal.if ask x yes no) = stmtsBlocks yes ++ stmtsBlocks (no.getD []) := by cases no <;> rfl
      have hw : terminalWrites (Terminal.if ask x yes no) = stmtsWrites yes ++ stmtsWrites (no.getD []) := by cases no <;> rfl
      have hf : stmtsFlat yes = true ∧ stmtsFlat (no.getD []) = true := by
        cases no with
        | none => simp only [terminalFlat, Bool.and_eq_true] at hu; exact ⟨hu.1, rfl⟩
        | some n => simp only [terminalFlat, Bool.and_eq_true] at hu; exact hu
      rw [hb, hw]
      refine ⟨?_, ⟨?_, hl₂.trans ha⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
      · rw [hl₁]
        refine .append ?_ (.refl _)
        simp only [nowBlocks]
        split
        · exact List.sublist_append_left _ _
        · exact List.sublist_append_right _ _
      · simp only [nowFlat]; split
        · exact hf.1
        · exact hf.2
      · rw [hl₃]; exact .refl _
      · simp only [nowWrites, hl₄, List.mem_append] at hy ⊢
        refine hy.imp_left fun hy => ?_
        split at hy
        · exact .inl hy
        · exact .inr hy
    · cases h
  | label b =>
    cases h
    refine ⟨?_, ⟨hu, hl₂.trans ha⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
    · rw [hl₁]; exact .refl _
    · rw [hl₃]; exact .refl _
    · simpa only [nowWrites, hl₄, terminalWrites] using hy
  | «try» b x handler =>
    cases h
    simp only [terminalFlat, Bool.and_eq_true] at hu
    refine ⟨?_, ⟨hu.1, framesFlat_cons.2 ⟨hu.2, hl₂.trans ha⟩⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
    · simp only [nowBlocks, framesBlocks, frameBlocks, hl₁, terminalBlocks, List.append_assoc]; exact .refl _
    · show (openBlocks (labeled label around)).Sublist _; rw [hl₃]; exact .refl _
    · simpa only [nowWrites, framesWrites, frameWrites, hl₄, terminalWrites, List.append_assoc] using hy

theorem act_writes (a : Action M.Op) {v v' : Vars M} {x : M.Value} (h : a.act Place.decl v = .gives x v') {y : Nat} (hy : y ∉ actionWrites a) : v' y = v y := by
  cases a with
  | load z => simp only [Action.act] at h; split at h <;> cases h; rfl
  | store k z w => simp only [Action.act] at h; split at h <;> cases h; exact ite_eq_right (by simpa [actionWrites] using hy)
  | declare k z => cases h; exact ite_eq_right (by simpa [actionWrites] using hy)
  | op => simp only [Action.act] at h; split at h <;> cases h

theorem setAll_other (xs : List Nat) {y : Nat} (hy : y ∉ xs) : ∀ (v : Vars M) (as : List M.Value), v.setAll xs as y = v y := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro v as
    simp only [List.mem_cons, not_or] at hy
    unfold Vars.setAll
    rw [ih hy.2]
    exact ite_eq_right hy.1

theorem finish_writes (a : Action M.Op) (v : Vars M) (x : M.Value) {y : Nat} (hy : y ∉ actionWrites a) : (a.finish Place.decl v x).2 y = v y := by
  unfold Action.finish
  split
  · split
    · rfl
    · exact setAll_other _ hy _ _
  · rfl

/-- What is left at a place. -/
def codeBlocks (now : Tree.Now Op Ask) (around : List (Frame Op Ask)) : List (Scope Ask × List (Stmt Op Ask)) := nowBlocks now ++ framesBlocks around
def codeWrites (now : Tree.Now Op Ask) (around : List (Frame Op Ask)) : List Nat := nowWrites now ++ framesWrites around

theorem LessOf.code {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v v' : Vars M} {p : At M} (h : LessOf around v' p)
    (hv : ∀ y, y ∉ nowWrites now → v' y = v y) : Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v p := by
  have h := h.mono (List.sublist_append_right (nowBlocks now) _) (.refl _) fun _ hx => List.mem_append_right (nowWrites now) hx
  cases p with
  | inside => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy => (h.2.2.2.2 y hy).trans (hv y fun h => hy (List.mem_append_left _ h))⟩
  | _ => trivial

/-- After a turn less is left, or the function is at the beginning of a block. -/
theorem turn_less {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} {p : At M} (hn : nowFlat now = true) (ha : framesFlat around = true)
    (h : turn (.inside now around v) = .goes p) :
    (∃ s body rest, now = .stmts (.scope s body :: rest) ∧ p = .inside (.stmts body) (.scope s :: .stmts rest :: around) v) ∨
      Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v p := by
  cases now with
  | stmts ss => cases ss with
    | nil => cases h; exact .inr ((done_less around v ha).code fun _ _ => rfl)
    | cons s rest =>
      have hn : stmtFlat s = true ∧ stmtsFlat rest = true := by simpa only [nowFlat, stmtsFlat, Bool.and_eq_true] using hn
      cases s with
      | instr i =>
        cases h
        obtain ⟨_, x, _, _⟩ := i
        refine .inr ⟨.refl _, ⟨rfl, framesFlat_cons.2 ⟨hn.2, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
        simp only [codeWrites, nowWrites, framesWrites, frameWrites, stmtsWrites, stmtWrites, instrWrites, List.mem_append] at hy ⊢
        rcases hy with hy | (hy | hy) | hy
        · exact .inl (.inl (.inr hy))
        · exact .inl (.inl (.inl hy))
        · exact .inl (.inr hy)
        · exact .inr hy
      | scope s body => cases h; exact .inl ⟨s, body, rest, rfl, rfl⟩
      | prunedScope s body =>
        cases h
        refine .inr ⟨?_, ⟨hn.1, framesFlat_cons.2 ⟨hn.2, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
        · simp only [codeBlocks, nowBlocks, framesBlocks, frameBlocks, stmtsBlocks, stmtBlocks, List.append_assoc]; exact .refl _
        · simpa only [codeWrites, nowWrites, framesWrites, frameWrites, stmtsWrites, stmtWrites, List.append_assoc] using hy
      | terminal u label id loc =>
        have := terminal_less label (.stmts rest :: around) u v hn.1 (framesFlat_cons.2 ⟨hn.2, ha⟩) h
        refine .inr (this.mono ?_ (.refl _) fun y hy => ?_)
        · simp only [codeBlocks, nowBlocks, framesBlocks, frameBlocks, stmtsBlocks, stmtBlocks, List.append_assoc]; exact .refl _
        · simpa only [codeWrites, nowWrites, framesWrites, frameWrites, stmtsWrites, stmtWrites, List.append_assoc] using hy
  | value u => cases u with
    | action a =>
      simp only [turn] at h
      split at h
      · next x v' ht => cases h; exact .inr ((give_less around v' x false ha).code fun y hy => act_writes a ht hy)
      · cases h
      · cases h
    | logical ask l r =>
      cases h
      refine .inr ⟨.refl _, ⟨rfl, framesFlat_cons.2 ⟨rfl, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simpa only [codeWrites, nowWrites, framesWrites, frameWrites, valueWrites, List.append_assoc] using hy
    | conditional ask t yes no =>
      cases h
      refine .inr ⟨.refl _, ⟨rfl, framesFlat_cons.2 ⟨rfl, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simpa only [codeWrites, nowWrites, framesWrites, frameWrites, valueWrites, List.append_assoc] using hy
    | sequence is u => cases is with
      | nil => cases h; exact .inr ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun _ hy => hy, fun _ _ => rfl⟩
      | cons i is =>
        cases h
        obtain ⟨_, x, _, _⟩ := i
        refine .inr ⟨.refl _, ⟨rfl, framesFlat_cons.2 ⟨rfl, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
        simp only [codeWrites, nowWrites, framesWrites, frameWrites, valueWrites, instrsWrites, instrWrites, List.mem_append] at hy ⊢
        rcases hy with hy | (hy | hy | hy) | hy
        · exact .inl (.inl (.inl (.inr hy)))
        · exact .inl (.inl (.inl (.inl hy)))
        · exact .inl (.inl (.inr hy))
        · exact .inl (.inr hy)
        · exact .inr hy
    | optional o ask obj rest =>
      cases h
      obtain ⟨_, x, _, _⟩ := obj
      refine .inr ⟨.refl _, ⟨rfl, framesFlat_cons.2 ⟨rfl, ha⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simp only [codeWrites, nowWrites, framesWrites, frameWrites, valueWrites, instrWrites, List.mem_append] at hy ⊢
      rcases hy with hy | (hy | hy) | hy
      · exact .inl (.inl (.inr hy))
      · exact .inl (.inl (.inl hy))
      · exact .inl (.inr hy)
      · exact .inr hy

theorem after_less {now : Tree.Now M.Op M.Ask} {around : List (Frame M.Op M.Ask)} {v : Vars M} (ha : framesFlat around = true) (e : End M.Value) :
    Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v (after (.inside now around v) e) := by
  cases now with
  | stmts => cases e <;> trivial
  | value u => cases u with
    | action a => cases e with
      | value x => exact (give_less around _ _ false ha).code fun y hy => finish_writes a v x hy
      | thrown x => exact (throws_less around v x ha).code fun _ _ => rfl
    | _ => cases e <;> trivial

end ReactCompiler.Blocks
