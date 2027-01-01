import ReactCompiler.Blocks.Places

/-!
# Parts of a tree

What a run of a tree does with the code that is left: it only gets less. So a block that is in no loop runs at most once in a call (`turn_blocks`), and a variable that the code
doesn't write keeps its value (`turn_less`). And a piece of code goes on alike whatever comes after it, until it is left (`turn_out`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {Op Ask : Type}

/-- The blocks that the function is in. -/
def openBlocks (fs : List (Frame Op Ask)) : List (Scope Ask) := fs.filterMap fun | .scope s => some s | _ => none

/-! ## Whatever comes after it -/

/-- The same place with more around it. -/
def under (t : List (Frame M.Op M.Ask)) : At M → At M
  | .inside now around vars => .inside now (around ++ t) vars
  | p => p

/-- The function has come to its end, or to where nothing is known. -/
def Over : At M → Prop
  | .inside _ _ _ => False
  | _ => True

/-- Where a function goes on with `t` when it has left the code before it. -/
inductive Leaves (t : List (Frame M.Op M.Ask)) : At M → Prop where
  | over {p} (h : Over p) : Leaves t p
  | done {v p} (h : done v t = .goes p) : Leaves t p
  | give {short a v p} (h : give short a v t = .goes p) : Leaves t p
  | throws {x handler around v a} (h : catches t = some (x, handler, around)) : Leaves t (.inside (.stmts handler) around (write v x a))
  | breaks {l around v} (h : breaks l t = some around) : Leaves t (.inside (.stmts []) around v)
  | continues {l loop around v} (h : continues l t = some (loop, around)) : Leaves t (loop.again around v)

/-- With `t` after the code that is left, an instruction that ends in this code is the same. -/
inductive Out (t : List (Frame M.Op M.Ask)) : At M → At M → Prop where
  | inside {now around vars} : Out t (.inside now around vars) (.inside now (around ++ t) vars)
  | left {p q} (hp : Over p) (hq : Leaves t q) : Out t p q

/-- What a turn of some code comes to with `t` after it. -/
inductive TurnOut (t : List (Frame M.Op M.Ask)) : Turn M (At M) → Turn M (At M) → Prop where
  | goes {now around vars} : TurnOut t (.goes (.inside now around vars)) (.goes (.inside now (around ++ t) vars))
  | runs {op vs} : TurnOut t (.runs op vs) (.runs op vs)
  | ends {e} : TurnOut t (.ends e) (.ends e)
  | stops {y} (hy : ∀ op vs, y ≠ .runs op vs) (h : ∀ q, y = .goes q → Leaves t q) : TurnOut t .stops y
  /-- This code is done, or something is thrown. -/
  | left {e y} (hy : ∀ op vs, y ≠ .runs op vs) (h : ∀ q, y = .goes q → Leaves t q) : TurnOut t (.ends e) y

section
variable (t : List (Frame M.Op M.Ask))

theorem breaks_append (l : Option Nat) (around : List (Frame Op Ask)) (t : List (Frame Op Ask)) :
    breaks l (around ++ t) = match breaks l around with | some a => some (a ++ t) | none => breaks l t := by
  induction around with
  | nil => rfl
  | cons f around ih =>
    cases f with
    | label | switch | body =>
      simp only [List.cons_append, breaks]
      split
      · rfl
      · exact ih
    | _ => exact ih

theorem continues_append (l : Option Nat) (around : List (Frame Op Ask)) (t : List (Frame Op Ask)) :
    continues l (around ++ t) = match continues l around with | some (loop, a) => some (loop, a ++ t) | none => continues l t := by
  induction around with
  | nil => rfl
  | cons f around ih =>
    cases f with
    | body =>
      simp only [List.cons_append, continues]
      split
      · rfl
      · exact ih
    | _ => exact ih

theorem catches_append (around : List (Frame Op Ask)) (t : List (Frame Op Ask)) :
    catches (around ++ t) = match catches around with | some (x, handler, a) => some (x, handler, a ++ t) | none => catches t := by
  induction around with
  | nil => rfl
  | cons f around ih =>
    cases f with
    | «try» => rfl
    | _ => exact ih

theorem choose_runs {ask : M.Ask} {a : Option M.Value} {y n : At M} {op : M.Op} {vs : List M.Value} : choose ask a y n ≠ .runs op vs := by
  unfold choose
  split <;> simp

theorem done_runs {v : Vars M} {op : M.Op} {vs : List M.Value} : done v t ≠ .runs op vs := by
  intro h
  unfold done at h
  split at h <;> first
    | (cases h; done)
    | (split at h
       · cases h
       · exact choose_runs h)

theorem give_runs {short : Bool} {a : Option M.Value} {v : Vars M} {op : M.Op} {vs : List M.Value} : give short a v t ≠ .runs op vs := by
  intro h
  unfold give at h
  split at h <;> first
    | (cases h; done)
    | exact choose_runs h
    | (split at h
       · cases h
       · exact choose_runs h)

theorem choose_out {ask : M.Ask} {a : Option M.Value} {now₁ now₂ : Tree.Now M} {around₁ around₂ : List (Frame M.Op M.Ask)} {v₁ v₂ : Vars M} :
    TurnOut t (choose ask a (.inside now₁ around₁ v₁) (.inside now₂ around₂ v₂)) (choose ask a (.inside now₁ (around₁ ++ t) v₁) (.inside now₂ (around₂ ++ t) v₂)) := by
  cases a with
  | none => exact .stops (nofun) fun _ h => by cases h
  | some a =>
    simp only [choose]
    split <;> exact .goes

theorem again_out (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (v : Vars M) : TurnOut t (.goes (l.again around v)) (.goes (l.again (around ++ t) v)) := by
  unfold Loop.again
  split <;> exact .goes

theorem done_out (around : List (Frame M.Op M.Ask)) (v : Vars M) (ho : openBlocks around = []) : TurnOut t (done v around) (done v (around ++ t)) := by
  cases around with
  | nil => exact .left (fun _ _ => done_runs t) fun _ h => .done h
  | cons f around =>
    cases f with
    | stmts | label | switch | «try» => exact .goes
    | body l => exact again_out t l around v
    | scope s => cases ho
    | _ => exact .stops (nofun) fun _ h => by cases h

theorem give_out (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : Option M.Value) (short : Bool) : TurnOut t (give short a v around) (give short a v (around ++ t)) := by
  cases around with
  | nil => exact .stops (fun _ _ => give_runs t) fun _ h => .give h
  | cons f around =>
    cases f with
    | assign | before | init | update => exact .goes
    | conditional | logical | test => exact choose_out t
    | optional =>
      simp only [List.cons_append, give]
      split
      · exact .goes
      · exact choose_out t
    | _ => exact .stops (nofun) fun _ h => by cases h

theorem labeled_append (label : Option Label) (around : List (Frame M.Op M.Ask)) : labeled label (around ++ t) = labeled label around ++ t := by
  unfold labeled
  split <;> rfl

theorem terminal_out (label : Option Label) (around : List (Frame M.Op M.Ask)) (u : Terminal M.Op M.Ask) (v : Vars M) :
    TurnOut t (u.turn label around v) (u.turn label (around ++ t) v) := by
  cases u with
  | «break» l how =>
    have left (label : Option Nat) : TurnOut t (match breaks label around with | some around => .goes (.inside (.stmts []) around v) | none => .stops)
        (match breaks label (around ++ t) with | some around => .goes (.inside (.stmts []) around v) | none => .stops) := by
      rw [breaks_append]
      cases breaks label around with
      | some a => exact .goes
      | none => cases hb : breaks label t with
        | some a => exact .stops (nofun) fun _ h => by cases h; exact .breaks hb
        | none => exact .stops (nofun) fun _ h => by cases h
    cases how with
    | implicit => exact .goes
    | labeled | unlabeled => exact left _
  | «continue» l how =>
    have left (label : Option Nat) : TurnOut t (match continues label around with | some (loop, around) => .goes (loop.again around v) | none => .stops)
        (match continues label (around ++ t) with | some (loop, around) => .goes (loop.again around v) | none => .stops) := by
      rw [continues_append]
      cases continues label around with
      | some p => exact again_out t p.1 p.2 v
      | none => cases hb : continues label t with
        | some p => exact .stops (nofun) fun _ h => by cases h; exact .continues hb
        | none => exact .stops (nofun) fun _ h => by cases h
    cases how with
    | implicit => exact .goes
    | labeled | unlabeled => exact left _
  | «return» x =>
    simp only [Terminal.turn]
    split
    · exact .ends
    · exact .stops (nofun) fun _ h => by cases h
  | throw x =>
    simp only [Terminal.turn, catches_append]
    cases catches around with
    | some p => exact .goes
    | none =>
      simp only
      cases hc : catches t with
      | some p =>
        simp only
        split
        · exact .left (nofun) fun _ h => by cases h; exact .throws hc
        · exact .stops (nofun) fun _ h => by cases h; exact .throws hc
      | none =>
        simp only
        split
        · exact .ends
        · exact .stops (nofun) fun _ h => by cases h
  | switch ask x cases =>
    simp only [Terminal.turn]
    split
    · rw [labeled_append]; exact .goes
    · exact .stops (nofun) fun _ h => by cases h
  | «if» ask x yes no => simp only [Terminal.turn, labeled_append]; exact choose_out t
  | label b => simp only [Terminal.turn, labeled_append]; exact .goes
  | «try» b x handler => simp only [Terminal.turn, labeled_append]; exact .goes
  | doWhile | «while» | «for» | forOf | forIn => exact .goes

theorem turn_out {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} (ho : openBlocks around = []) :
    TurnOut t (turn (.inside now around v)) (turn (.inside now (around ++ t) v)) := by
  cases now with
  | given short a => exact give_out t around v a short
  | stmts ss => cases ss with
    | nil => exact done_out t around v ho
    | cons s rest => cases s with
      | terminal u label id loc => exact terminal_out t label (.stmts rest :: around) u v
      | _ => exact .goes
  | value u => cases u with
    | action a =>
      simp only [turn]
      split
      · exact .goes
      · exact .runs
      · exact .stops (nofun) fun _ h => by cases h
    | sequence is u => cases is <;> exact .goes
    | _ => exact .goes

theorem after_out {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} (e : End M.Value) :
    Out t (after (.inside now around v) e) (after (.inside now (around ++ t) v) e) := by
  cases now with
  | stmts | given => cases e <;> exact .left trivial (.over trivial)
  | value u => cases u with
    | action a => cases e with
      | value => exact .inside
      | thrown a =>
        show Out t (match catches around with | some (x', handler, around) => .inside (.stmts handler) around (write v x' a) | none => .ends (.thrown a))
          (match catches (around ++ t) with | some (x', handler, around) => .inside (.stmts handler) around (write v x' a) | none => .ends (.thrown a))
        rw [catches_append]
        cases catches around with
        | some p => exact .inside
        | none => cases hc : catches t with
          | some p => exact .left trivial (.throws hc)
          | none => exact .left trivial (.over trivial)
    | _ => cases e <;> exact .left trivial (.over trivial)

end

/-- A piece of code goes on alike whatever comes after it, as long as it isn't left. -/
theorem runs_under {t : List (Frame M.Op M.Ask)} {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} {op : M.Op} {vs : List M.Value}
    (ho : openBlocks around = []) (h : turn (.inside now around v) = .runs op vs) : turn (.inside now (around ++ t) v) = .runs op vs := by
  have := turn_out t (now := now) (around := around) (v := v) ho
  rw [h] at this
  generalize turn (.inside now (around ++ t) v) = x at this ⊢
  cases this; rfl

theorem after_under {t : List (Frame M.Op M.Ask)} {now now' : Tree.Now M} {around around' : List (Frame M.Op M.Ask)} {v v' : Vars M} {e : End M.Value}
    (h : after (.inside now around v) e = .inside now' around' v') : after (.inside now (around ++ t) v) e = .inside now' (around' ++ t) v' := by
  have := after_out t (now := now) (around := around) (v := v) e
  rw [h] at this
  generalize after (.inside now (around ++ t) v) e = x at this ⊢
  cases this with
  | inside => rfl
  | left h => cases h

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

def nowBlocks : Tree.Now M → List (Scope M.Ask × List (Stmt M.Op M.Ask))
  | .stmts rest => stmtsBlocks rest
  | .value _ | .given _ _ => []

def nowFlat : Tree.Now M → Bool
  | .stmts rest => stmtsFlat rest
  | .value _ | .given _ _ => true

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

def nowWrites : Tree.Now M → List Nat
  | .stmts rest => stmtsWrites rest
  | .value v => valueWrites v
  | .given _ _ => []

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

theorem framesFlat_cons {f : Frame Op Ask} {around : List (Frame Op Ask)} : framesFlat (f :: around) = true ↔ frameFlat f = true ∧ framesFlat around = true := by
  simp only [framesFlat, List.all_cons, Bool.and_eq_true]

theorem framesBlocks_append (xs ys : List (Frame Op Ask)) : framesBlocks (xs ++ ys) = framesBlocks xs ++ framesBlocks ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, framesBlocks, ih, List.append_assoc]

theorem framesWrites_append (xs ys : List (Frame Op Ask)) : framesWrites (xs ++ ys) = framesWrites xs ++ framesWrites ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, framesWrites, ih, List.append_assoc]

/-- The last part of what is around. -/
theorem LessOf.part {around around' : List (Frame M.Op M.Ask)} {v : Vars M} {p : At M} (h : LessOf around' v p) (hs : around' <:+ around) : LessOf around v p := by
  obtain ⟨xs, rfl⟩ := hs
  refine h.mono ?_ ?_ fun x hx => ?_
  · rw [framesBlocks_append]; exact List.sublist_append_right _ _
  · simp only [openBlocks, List.filterMap_append]; exact List.sublist_append_right _ _
  · rw [framesWrites_append]; exact List.mem_append_right _ hx

theorem framesFlat_part {around around' : List (Frame Op Ask)} (h : framesFlat around = true) (hs : around' <:+ around) : framesFlat around' = true := by
  obtain ⟨xs, rfl⟩ := hs
  simp only [framesFlat, List.all_append, Bool.and_eq_true] at h ⊢
  exact h.2

theorem breaks_part {l : Option Nat} {around around' : List (Frame Op Ask)} (h : breaks l around = some around') : ∃ f, f :: around' <:+ around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    have later (h : breaks l around = some around') : ∃ g, g :: around' <:+ f :: around := let ⟨g, hg⟩ := ih h; ⟨g, hg.trans (List.suffix_cons _ _)⟩
    cases f with
    | label | switch | body =>
      simp only [breaks] at h
      split at h
      · cases h; exact ⟨_, List.suffix_rfl⟩
      · exact later h
    | _ => exact later h

theorem continues_part {l : Option Nat} {around around' : List (Frame Op Ask)} {loop : Loop Op Ask} (h : continues l around = some (loop, around')) : .body loop :: around' <:+ around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    cases f with
    | body =>
      simp only [continues] at h
      split at h
      · cases h; exact List.suffix_rfl
      · exact (ih h).trans (List.suffix_cons _ _)
    | _ => exact (ih h).trans (List.suffix_cons _ _)

theorem catches_part {around around' : List (Frame Op Ask)} {x : Option Place} {handler : List (Stmt Op Ask)} (h : catches around = some (x, handler, around')) :
    .try x handler :: around' <:+ around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    cases f with
    | «try» => cases h; exact List.suffix_rfl
    | _ => exact (ih h).trans (List.suffix_cons _ _)

theorem write_other {v : Vars M} {x : Option Place} {a : Option M.Value} {y : Nat} (h : y ∉ placeList x) : Tree.write v x a y = v y := by
  cases x with
  | none => rfl
  | some x => simp only [placeList, List.mem_singleton] at h; exact ite_eq_right h

/-- Only what is around goes on. -/
theorem rest_less {around : List (Frame M.Op M.Ask)} (v : Vars M) (ha : framesFlat around = true) : LessOf around v (.inside (.stmts []) around v) :=
  ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩

theorem again_less (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) (v : Vars M) (ha : framesFlat (.body l :: around) = true) :
    LessOf (.body l :: around) v (l.again around v) := by
  obtain ⟨hl, ha⟩ := framesFlat_cons.1 ha
  simp only [frameFlat, Bool.and_eq_true] at hl
  unfold Loop.again
  split
  · next u hu =>
    refine ⟨by exact .refl _, ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hl.1, hl.2], ha⟩⟩, .refl _, fun x hx => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, hu, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inr (.inl hx))
    · exact .inl hx
    · exact .inr hx
  · next hu =>
    refine ⟨by exact .refl _, ⟨rfl, framesFlat_cons.2 ⟨by simp [frameFlat, hl.1, hl.2], ha⟩⟩, .refl _, fun x hx => ?_, fun _ _ => rfl⟩
    simp only [nowWrites, framesWrites, frameWrites, loopWrites, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl hx
    · exact .inr hx

theorem choose_goes {ask : M.Ask} {a : Option M.Value} {y n p : At M} (h : choose ask a y n = .goes p) : p = y ∨ p = n := by
  unfold choose at h
  split at h <;> cases h
  split
  · exact .inl rfl
  · exact .inr rfl

theorem done_less (around : List (Frame M.Op M.Ask)) (v : Vars M) (ha : framesFlat around = true) {p : At M} (h : done v around = .goes p) : LessOf around v p := by
  cases around with
  | nil => cases h
  | cons f around =>
    obtain ⟨hf, hr⟩ := framesFlat_cons.1 ha
    have rest := (rest_less v hr).part (List.suffix_cons f around)
    cases f with
    | stmts rest => cases h; exact ⟨.refl _, ⟨hf, hr⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩
    | body l => cases h; exact again_less l around v ha
    | label _ | switch | «try» _ _ => cases h; exact rest
    | scope s =>
      simp only [done] at h
      cases hs : s.earlyReturn with
      | none => rw [hs] at h; cases h; exact rest
      | some r =>
        rw [hs] at h
        rcases choose_goes h with rfl | rfl
        · exact ⟨List.nil_sublist _, ⟨rfl, rfl⟩, List.nil_sublist _, fun _ hx => (by cases hx), fun _ _ => rfl⟩
        · exact rest
    | _ => cases h

theorem give_less (around : List (Frame M.Op M.Ask)) (v : Vars M) (a : Option M.Value) (short : Bool) (ha : framesFlat around = true) {p : At M}
    (h : give short a v around = .goes p) : LessOf around v p := by
  cases around with
  | nil => cases h
  | cons f around =>
    obtain ⟨hf, hr⟩ := framesFlat_cons.1 ha
    clear ha
    cases f with
    | assign x rest =>
      cases h
      refine ⟨.refl _, ⟨hf, hr⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
      · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
      · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | before x rest u =>
      cases h
      refine ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
      · simp only [framesWrites, frameWrites, nowWrites, valueWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
      · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | logical ask right =>
      rcases choose_goes h with rfl | rfl
      · exact ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun _ hx => List.mem_append_right _ hx, fun _ _ => rfl⟩
      · exact ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩
    | conditional ask yes no =>
      rcases choose_goes h with rfl | rfl <;> refine ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩ <;>
        simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢
      · exact hy.imp_left .inl
      · exact hy.imp_left .inr
    | optional ask x rest =>
      simp only [give] at h
      split at h
      · cases h; exact ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun _ hx => List.mem_append_right _ hx, fun _ _ => rfl⟩
      · rcases choose_goes h with rfl | rfl
        · refine ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩
          · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
          · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
        · refine ⟨.refl _, ⟨rfl, hr⟩, .refl _, fun y hy => List.mem_append_right _ hy, fun y hy => write_other fun h => hy ?_⟩
          simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)
    | init l | update l =>
      cases h
      refine ⟨by exact .refl _, ⟨rfl, framesFlat_cons.2 ⟨hf, hr⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
      simp only [framesWrites, frameWrites, loopWrites, nowWrites, List.mem_append] at hy ⊢
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl hy
      · exact .inr hy
    | test l =>
      simp only [frameFlat, Bool.and_eq_true] at hf
      have hb : stmtsBlocks l.body = [] := List.isEmpty_iff.1 hf.1
      rcases choose_goes h with rfl | rfl
      · refine ⟨by simp [nowBlocks, framesBlocks, frameBlocks, hb], ⟨hf.2, framesFlat_cons.2 ⟨by simp [frameFlat, hf.1, hf.2], hr⟩⟩, .refl _, fun y hy => ?_, fun _ _ => rfl⟩
        simp only [framesWrites, frameWrites, loopWrites, nowWrites, List.mem_append] at hy ⊢
        rcases hy with hy | hy | hy
        · exact .inl (.inr (.inr hy))
        · exact .inl hy
        · exact .inr hy
      · exact (rest_less v hr).part (List.suffix_cons _ _)
    | _ => cases h

/-- When something is thrown, the handler is a part of what is around. -/
theorem catches_less {around around' : List (Frame M.Op M.Ask)} {x : Option Place} {handler : List (Stmt M.Op M.Ask)} (v : Vars M) (a : Option M.Value)
    (ha : framesFlat around = true) (h : catches around = some (x, handler, around')) : LessOf around v (.inside (.stmts handler) around' (write v x a)) := by
  have hs := catches_part h
  obtain ⟨hf, hr⟩ := framesFlat_cons.1 (framesFlat_part ha hs)
  refine LessOf.part (around' := .try x handler :: around') ⟨.refl _, ⟨hf, hr⟩, .refl _, fun y hy => ?_, fun y hy => write_other fun h => hy ?_⟩ hs
  · simp only [framesWrites, frameWrites, nowWrites, List.mem_append] at hy ⊢; exact hy.imp_left .inr
  · simp only [framesWrites, frameWrites, List.mem_append]; exact .inl (.inl h)

theorem breaks_less {label : Option Nat} {around around' : List (Frame M.Op M.Ask)} (v : Vars M) (ha : framesFlat around = true) (h : breaks label around = some around') :
    LessOf around v (.inside (.stmts []) around' v) := by
  obtain ⟨f, hs⟩ := breaks_part h
  have hs := (List.suffix_cons f around').trans hs
  exact (rest_less v (framesFlat_part ha hs)).part hs

theorem continues_less {label : Option Nat} {around around' : List (Frame M.Op M.Ask)} {loop : Loop M.Op M.Ask} (v : Vars M) (ha : framesFlat around = true)
    (h : continues label around = some (loop, around')) : LessOf around v (loop.again around' v) :=
  (again_less loop around' v (framesFlat_part ha (continues_part h))).part (continues_part h)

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

/-- Some statements of a `switch`. -/
def CasePart (cases : List (Case Op Ask)) (body : List (Stmt Op Ask)) : Prop :=
  (stmtsBlocks body).Sublist (casesBlocks cases) ∧ (casesFlat cases = true → stmtsFlat body = true) ∧ ∀ x ∈ stmtsWrites body, x ∈ casesWrites cases

/-- What a `switch` goes on with is a part of it. -/
theorem arms_part (cases : List (Case Op Ask)) : CasePart cases (Case.default cases) ∧ ∀ a ∈ Case.arms cases, CasePart cases a.2 := by
  have all (t : Option Place) (b : List (Stmt Op Ask)) (cases : List (Case Op Ask)) : CasePart (⟨t, b⟩ :: cases) (b ++ cases.flatMap Case.body) := by
    unfold CasePart
    rw [stmtsBlocks_append, cases_blocks, stmtsFlat_append, cases_flat, stmtsWrites_append, cases_writes]
    exact ⟨.refl _, id, fun _ h => h⟩
  have more (t : Option Place) (b : List (Stmt Op Ask)) {cases : List (Case Op Ask)} {body : List (Stmt Op Ask)} (h : CasePart cases body) : CasePart (⟨t, b⟩ :: cases) body := by
    refine ⟨h.1.trans (List.sublist_append_right _ _), fun hf => h.2.1 ?_, fun x hx => List.mem_append_right _ (h.2.2 x hx)⟩
    simp only [casesFlat, Bool.and_eq_true] at hf
    exact hf.2
  induction cases with
  | nil => exact ⟨⟨.refl _, id, fun _ h => h⟩, fun a ha => by cases ha⟩
  | cons c cases ih =>
    obtain ⟨t, b⟩ := c
    cases t with
    | none => exact ⟨all none b cases, fun a ha => more none b (ih.2 a ha)⟩
    | some x =>
      refine ⟨more _ b ih.1, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact all (some x) b cases
      · exact more _ b (ih.2 a ha)

theorem labeled_blocks (l : Option Label) (around : List (Frame Op Ask)) : framesBlocks (labeled l around) = framesBlocks around ∧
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
  | «break» l how =>
    have left {label : Option Nat} (h : (match breaks label around with | some around => .goes (.inside (.stmts []) around v) | none => .stops : Turn M (At M)) = .goes p) : LessOf around v p := by
      cases hb : breaks label around with
      | some a => rw [hb] at h; cases h; exact breaks_less v ha hb
      | none => rw [hb] at h; cases h
    cases how with
    | implicit => cases h; exact frames (rest_less v ha)
    | labeled | unlabeled => exact frames (left h)
  | «continue» l how =>
    have left {label : Option Nat} (h : (match continues label around with | some (loop, around) => .goes (loop.again around v) | none => .stops : Turn M (At M)) = .goes p) :
        LessOf around v p := by
      cases hb : continues label around with
      | some a => rw [hb] at h; cases h; exact continues_less v ha hb
      | none => rw [hb] at h; cases h
    cases how with
    | implicit => cases h; exact frames (rest_less v ha)
    | labeled | unlabeled => exact frames (left h)
  | «return» x =>
    simp only [Terminal.turn] at h
    split at h <;> cases h
  | throw x =>
    simp only [Terminal.turn] at h
    cases hc : catches around with
    | some a => rw [hc] at h; cases h; exact frames (catches_less v _ ha hc)
    | none => rw [hc] at h; simp only at h; split at h <;> cases h
  | switch ask x cases =>
    simp only [Terminal.turn] at h
    split at h
    · next body hp =>
      cases h
      obtain ⟨a, _, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨hd, hr⟩ := arms_part cases
      have hpart : CasePart cases body := by
        rcases pick_mem _ _ _ _ _ _ hp with rfl | ⟨y, hy⟩
        · exact hd
        · obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
          cases e; exact hr q hq
      refine ⟨?_, ⟨hpart.2.1 hu, framesFlat_cons.2 ⟨rfl, hl₂.trans ha⟩⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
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
    have hb : terminalBlocks (Terminal.if ask x yes no) = stmtsBlocks yes ++ stmtsBlocks (no.getD []) := by cases no <;> rfl
    have hw : terminalWrites (Terminal.if ask x yes no) = stmtsWrites yes ++ stmtsWrites (no.getD []) := by cases no <;> rfl
    have hf : stmtsFlat yes = true ∧ stmtsFlat (no.getD []) = true := by
      cases no with
      | none => simp only [terminalFlat, Bool.and_eq_true] at hu; exact ⟨hu.1, rfl⟩
      | some n => simp only [terminalFlat, Bool.and_eq_true] at hu; exact hu
    rw [hb, hw]
    rcases choose_goes h with rfl | rfl
    · refine ⟨?_, ⟨hf.1, hl₂.trans ha⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
      · rw [hl₁]; exact (List.sublist_append_left _ _).append (.refl _)
      · rw [hl₃]; exact .refl _
      · simp only [nowWrites, hl₄, List.mem_append] at hy ⊢; exact hy.imp_left .inl
    · refine ⟨?_, ⟨hf.2, hl₂.trans ha⟩, ?_, fun y hy => ?_, fun _ _ => rfl⟩
      · rw [hl₁]; exact (List.sublist_append_right _ _).append (.refl _)
      · rw [hl₃]; exact .refl _
      · simp only [nowWrites, hl₄, List.mem_append] at hy ⊢; exact hy.imp_left .inr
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

theorem act_writes (a : Action M.Op) {v v' : Vars M} {x : Option M.Value} (h : a.act Place.decl v = .gives x v') {y : Nat} (hy : y ∉ actionWrites a) : v' y = v y := by
  cases a with
  | load z => cases h; rfl
  | store k z w => cases h; exact ite_eq_right (by simpa [actionWrites] using hy)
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

theorem finish_writes (xs : List Nat) (v : Vars M) (x : M.Value) {y : Nat} (hy : y ∉ xs) : (v.finish x xs).2 y = v y := by
  cases xs with
  | nil => rfl
  | cons z xs => exact setAll_other _ hy _ _

theorem targets_writes (a : Action Op) : a.targets.map Place.decl = actionWrites a := by cases a <;> rfl

/-- What is left at a place. -/
def codeBlocks (now : Tree.Now M) (around : List (Frame M.Op M.Ask)) : List (Scope M.Ask × List (Stmt M.Op M.Ask)) := nowBlocks now ++ framesBlocks around
def codeWrites (now : Tree.Now M) (around : List (Frame M.Op M.Ask)) : List Nat := nowWrites now ++ framesWrites around

theorem LessOf.code {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v v' : Vars M} {p : At M} (h : LessOf around v' p)
    (hv : ∀ y, y ∉ nowWrites now → v' y = v y) : Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v p := by
  have h := h.mono (List.sublist_append_right (nowBlocks now) _) (.refl _) fun _ hx => List.mem_append_right (nowWrites now) hx
  cases p with
  | inside => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy => (h.2.2.2.2 y hy).trans (hv y fun h => hy (List.mem_append_left _ h))⟩
  | _ => trivial

/-- After a turn less is left, or the function is at the beginning of a block. -/
theorem turn_less {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} {p : At M} (hn : nowFlat now = true) (ha : framesFlat around = true)
    (h : turn (.inside now around v) = .goes p) :
    (∃ s body rest, now = .stmts (.scope s body :: rest) ∧ p = .inside (.stmts body) (.scope s :: .stmts rest :: around) v) ∨
      Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v p := by
  cases now with
  | given short a => exact .inr ((give_less around v a short ha h).code fun _ _ => rfl)
  | stmts ss => cases ss with
    | nil => exact .inr ((done_less around v ha h).code fun _ _ => rfl)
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
      · next x v' ht =>
        cases h
        have : LessOf around v' (.inside (.given false x) around v') := ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩
        exact .inr (this.code fun y hy => act_writes a ht hy)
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

theorem after_less {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} (ha : framesFlat around = true) (e : End M.Value) :
    Less (codeBlocks now around) (openBlocks around) (codeWrites now around) v (after (.inside now around v) e) := by
  cases now with
  | stmts | given => cases e <;> trivial
  | value u => cases u with
    | action a => cases e with
      | value x =>
        refine LessOf.code (now := .value (.action a)) (v' := (v.finish x (a.targets.map Place.decl)).2) ⟨.refl _, ⟨rfl, ha⟩, .refl _, fun _ hx => hx, fun _ _ => rfl⟩ fun y hy => ?_
        exact finish_writes _ v x (by rw [targets_writes]; exact hy)
      | thrown x =>
        show Less _ _ _ v (match catches around with | some (x', handler, around) => .inside (.stmts handler) around (write v x' x) | none => .ends (.thrown x))
        cases hc : catches around with
        | some p => exact (catches_less v (some x) ha hc).code fun _ _ => rfl
        | none => trivial
    | _ => cases e <;> trivial

end ReactCompiler.Blocks
