import ReactCompiler.Flow.Tree

/-!
# What a place of a tree reads

A function goes alike from two places with the same code when the variables that this code can read have values that go together (`turn_rel`, `after_rel`). What the other variables are
makes no difference. And a piece of code does the same whatever comes after it (`turn_under`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {Op Ask : Type}

/-! ## The variables that code reads -/

def actionReads : Action Op → List Nat
  | .load x => [x.decl]
  | .store _ _ y => [y.decl]
  | .declare _ _ => []
  | .op _ args _ _ => args.map Place.decl

mutual
def valueReads : Value Op Ask → List Nat
  | .action a => actionReads a
  | .logical _ l r => valueReads l ++ valueReads r
  | .conditional _ t y n => valueReads t ++ (valueReads y ++ valueReads n)
  | .sequence is v => instrsReads is ++ valueReads v
  | .optional _ _ o r => instrReads o ++ valueReads r
def instrReads : Instr Op Ask → List Nat
  | ⟨_, _, v, _⟩ => valueReads v
def instrsReads : List (Instr Op Ask) → List Nat
  | [] => []
  | i :: is => instrReads i ++ instrsReads is
end

/-- A block that ends reads its dependencies again, and what goes into the cache, and whether the function returns. -/
def scopeReads (s : Scope Ask) : List Nat :=
  s.dependencies.map (·.place.decl) ++ (s.declarations.map (·.1.decl) ++ s.reassignments.map Place.decl) ++
    match s.earlyReturn with
    | some r => [r.test.decl, r.value.decl]
    | none => []

mutual
def stmtReads : Stmt Op Ask → List Nat
  | .instr i => instrReads i
  | .terminal t _ _ _ => terminalReads t
  | .scope s body => stmtsReads body ++ scopeReads s
  | .prunedScope _ body => stmtsReads body
def stmtsReads : List (Stmt Op Ask) → List Nat
  | [] => []
  | s :: ss => stmtReads s ++ stmtsReads ss
def terminalReads : Terminal Op Ask → List Nat
  | .break _ _ | .continue _ _ => []
  | .return x | .throw x => [x.decl]
  | .switch _ x cases => x.decl :: casesReads cases
  | .doWhile b _ t => stmtsReads b ++ valueReads t
  | .while _ t b => valueReads t ++ stmtsReads b
  | .for i _ t u b => valueReads i ++ (valueReads t ++ ((match u with | some u => valueReads u | none => []) ++ stmtsReads b))
  | .forOf i _ t b => valueReads i ++ (valueReads t ++ stmtsReads b)
  | .forIn _ i b => valueReads i ++ stmtsReads b
  | .if _ x y n => x.decl :: (stmtsReads y ++ match n with | some n => stmtsReads n | none => [])
  | .label b => stmtsReads b
  | .try b _ h => stmtsReads b ++ stmtsReads h
def casesReads : List (Case Op Ask) → List Nat
  | [] => []
  | ⟨t, b⟩ :: cs => (match t with | some x => [x.decl] | none => []) ++ (stmtsReads b ++ casesReads cs)
end

def loopReads (l : Loop Op Ask) : List Nat := valueReads l.test ++ ((match l.update with | some u => valueReads u | none => []) ++ stmtsReads l.body)

def frameReads : Frame Op Ask → List Nat
  | .stmts rest => stmtsReads rest
  | .assign _ rest => stmtsReads rest
  | .before _ rest v => instrsReads rest ++ valueReads v
  | .logical _ r => valueReads r
  | .conditional _ y n => valueReads y ++ valueReads n
  | .optional _ _ r => valueReads r
  | .init l | .test l | .body l | .update l => loopReads l
  | .label _ | .switch => []
  | .try _ h => stmtsReads h
  | .scope s => scopeReads s

def framesReads : List (Frame Op Ask) → List Nat
  | [] => []
  | f :: fs => frameReads f ++ framesReads fs

def nowReads : Tree.Now M → List Nat
  | .stmts rest => stmtsReads rest
  | .value v => valueReads v
  | .given _ _ => []

/-! ## Values that go together -/

/-- Both are none, or two that go together. -/
inductive Maybe {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop where
  | none : Maybe R none none
  | some {a b} (h : R a b) : Maybe R (some a) (some b)

/-- These variables have values that go together. -/
def VarsRel (R : M.Value → M.Value → Prop) (X : List Nat) (v w : Vars M) : Prop := ∀ x ∈ X, Maybe R (v x) (w x)

/-- A function can't tell values that go together. -/
structure Agrees (R : M.Value → M.Value → Prop) : Prop where
  answer : ∀ {vs ws} (a : M.Ask), Pairs R vs ws → M.answer a vs = M.answer a ws
  undefined : R M.undefined M.undefined
  parts : ∀ {v w}, R v w → Pairs R (M.parts v) (M.parts w)

/-- The same code, or two values that go together. -/
inductive NowRel (R : M.Value → M.Value → Prop) : Tree.Now M → Tree.Now M → Prop where
  | stmts {ss} : NowRel R (.stmts ss) (.stmts ss)
  | value {v} : NowRel R (.value v) (.value v)
  | given {short a b} (h : Maybe R a b) : NowRel R (.given short a) (.given short b)

/-- Places with the same code, where the variables that it reads go together. -/
inductive AtRel (R : M.Value → M.Value → Prop) : At M → At M → Prop where
  | inside {now now' around v w} (hn : NowRel R now now') (h : VarsRel R (nowReads now ++ framesReads around) v w) : AtRel R (.inside now around v) (.inside now' around w)
  | ends {d e} (h : End.Alike R d e) : AtRel R (.ends d) (.ends e)
  | stops : AtRel R .stops .stops

inductive TurnRel (R : M.Value → M.Value → Prop) : Turn M (At M) → Turn M (At M) → Prop where
  | goes {p q} (h : AtRel R p q) : TurnRel R (.goes p) (.goes q)
  | runs {op vs ws} (h : Pairs R vs ws) : TurnRel R (.runs op vs) (.runs op ws)
  | ends {d e} (h : End.Alike R d e) : TurnRel R (.ends d) (.ends e)
  | stops : TurnRel R .stops .stops

section
variable {R : M.Value → M.Value → Prop} {X Y : List Nat} {v w : Vars M}

theorem VarsRel.mono (h : VarsRel R X v w) (hs : ∀ x ∈ Y, x ∈ X) : VarsRel R Y v w := fun x hx => h x (hs x hx)

theorem VarsRel.left (h : VarsRel R (X ++ Y) v w) : VarsRel R X v w := h.mono fun _ h => List.mem_append_left _ h
theorem VarsRel.right (h : VarsRel R (X ++ Y) v w) : VarsRel R Y v w := h.mono fun _ h => List.mem_append_right _ h
theorem VarsRel.both (h : VarsRel R X v w) (h' : VarsRel R Y v w) : VarsRel R (X ++ Y) v w := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

theorem VarsRel.set (h : VarsRel R X v w) (x : Nat) {a b : Option M.Value} (hab : Maybe R a b) : VarsRel R X (v.set x a) (w.set x b) := fun y hy => by
  unfold Vars.set
  split
  · exact hab
  · exact h y hy

theorem VarsRel.setAll (xs : List Nat) : ∀ {v w : Vars M} {as bs : List M.Value}, VarsRel R X v w → Pairs R as bs → VarsRel R X (v.setAll xs as) (w.setAll xs bs) := by
  induction xs with
  | nil => exact fun h _ => h
  | cons x xs ih =>
    intro v w as bs h hp
    cases hp with
    | nil => exact ih (h.set x .none) .nil
    | cons ha hp => exact ih (h.set x (.some ha)) hp

theorem VarsRel.write (h : VarsRel R X v w) (x : Option Place) {a b : Option M.Value} (hab : Maybe R a b) : VarsRel R X (Tree.write v x a) (Tree.write w x b) := by
  cases x with
  | none => exact h
  | some x => exact h.set _ hab

/-- The same statements, and their variables go together. -/
theorem AtRel.stmts {ss : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} (h : VarsRel R (stmtsReads ss ++ framesReads around) v w) :
    AtRel R (.inside (.stmts ss) around v) (.inside (.stmts ss) around w) := .inside .stmts h

theorem AtRel.value {u : Value M.Op M.Ask} {around : List (Frame M.Op M.Ask)} (h : VarsRel R (valueReads u ++ framesReads around) v w) :
    AtRel R (.inside (.value u) around v) (.inside (.value u) around w) := .inside .value h

theorem AtRel.given {short : Bool} {a b : Option M.Value} {around : List (Frame M.Op M.Ask)} (hab : Maybe R a b) (h : VarsRel R (framesReads around) v w) :
    AtRel R (.inside (.given short a) around v) (.inside (.given short b) around w) := .inside (.given hab) h

theorem VarsRel.read (xs : List Nat) (h : VarsRel R xs v w) : Maybe (Pairs R) (v.read xs) (w.read xs) := by
  induction xs with
  | nil => exact .some .nil
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (h.mono fun y hy => List.mem_cons_of_mem _ hy)
    unfold Vars.read
    revert hx
    generalize v x = a, w x = b
    intro hx
    cases hx with
    | none => exact .none
    | some ha =>
      simp only [Option.bind_some]
      revert hs
      generalize v.read xs = as, w.read xs = bs
      intro hs
      cases hs with
      | none => exact .none
      | some hs => exact .some (.cons ha hs)

end

/-! ## What is around -/

theorem breaks_reads {label : Option Nat} {around around' : List (Frame Op Ask)} (h : breaks label around = some around') : ∀ x ∈ framesReads around', x ∈ framesReads around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    have later (h : breaks label around = some around') (x : Nat) (hx : x ∈ framesReads around') : x ∈ framesReads (f :: around) := List.mem_append_right _ (ih h x hx)
    unfold breaks at h
    split at h <;> first
      | (cases h; done)
      | exact later h
      | (rename_i heq; cases heq
         split at h
         · cases h; exact fun _ hx => List.mem_append_right _ hx
         · exact later h)
      | (rename_i heq; cases heq; exact later h)

theorem continues_reads {label : Option Nat} {around around' : List (Frame Op Ask)} {l : Loop Op Ask} (h : continues label around = some (l, around')) :
    ∀ x ∈ loopReads l ++ framesReads around', x ∈ framesReads around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    have later (h : continues label around = some (l, around')) (x : Nat) (hx : x ∈ loopReads l ++ framesReads around') : x ∈ framesReads (f :: around) :=
      List.mem_append_right _ (ih h x hx)
    unfold continues at h
    split at h
    · cases h
    · rename_i heq; cases heq
      split at h
      · cases h; exact fun _ hx => hx
      · exact later h
    · rename_i heq; cases heq; exact later h

theorem catches_reads {around around' : List (Frame Op Ask)} {x : Option Place} {handler : List (Stmt Op Ask)} (h : catches around = some (x, handler, around')) :
    ∀ y ∈ stmtsReads handler ++ framesReads around', y ∈ framesReads around := by
  induction around with
  | nil => cases h
  | cons f around ih =>
    unfold catches at h
    split at h
    · cases h
    · rename_i heq; cases heq; cases h; exact fun _ hx => hx
    · rename_i heq; cases heq; exact fun y hy => List.mem_append_right _ (ih h y hy)

section
variable {R : M.Value → M.Value → Prop} (hR : Agrees R)
include hR

theorem answer_one (a : M.Ask) {x y : M.Value} (h : R x y) : M.answer a [x] = M.answer a [y] := hR.answer a (.cons h .nil)

theorem choose_rel (ask : M.Ask) {a b : Option M.Value} (h : Maybe R a b) {y₁ n₁ y₂ n₂ : At M} (hy : AtRel R y₁ y₂) (hn : AtRel R n₁ n₂) :
    TurnRel R (choose ask a y₁ n₁) (choose ask b y₂ n₂) := by
  cases h with
  | none => exact .stops
  | some h =>
    simp only [choose, answer_one hR ask h]
    split
    · exact .goes hy
    · exact .goes hn

omit hR in
theorem again_rel (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (loopReads l ++ framesReads around) v w) :
    AtRel R (l.again around v) (l.again around w) := by
  unfold Loop.again
  split
  · next u hu =>
    refine .value (h.mono fun x hx => ?_)
    simp only [framesReads, frameReads, loopReads, hu, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inr (.inl hx))
    · exact .inl hx
    · exact .inr hx
  · next hu =>
    refine .value (h.mono fun x hx => ?_)
    simp only [framesReads, frameReads, loopReads, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl hx
    · exact .inr hx

theorem done_rel (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (framesReads around) v w) : TurnRel R (done v around) (done w around) := by
  cases around with
  | nil => exact .ends (.value hR.undefined)
  | cons f around =>
    have rest : AtRel R (.inside (.stmts []) around v) (.inside (.stmts []) around w) := .stmts h.right
    cases f with
    | stmts rest => exact .goes (.stmts h)
    | body l => exact .goes (again_rel l around h)
    | label _ | switch | «try» _ _ => exact .goes rest
    | scope s =>
      have hs := h.left
      simp only [frameReads, scopeReads] at hs
      simp only [done]
      cases hr : s.earlyReturn with
      | none => exact .goes rest
      | some r =>
        rw [hr] at hs
        refine choose_rel hR r.ask (hs r.test.decl (by simp)) (.stmts fun x hx => hs x ?_) rest
        simp only [stmtsReads, stmtReads, terminalReads, framesReads, List.append_nil, List.mem_singleton] at hx
        simp [hx]
    | _ => exact .stops

theorem give_rel (around : List (Frame M.Op M.Ask)) {v w : Vars M} {a b : Option M.Value} (h : VarsRel R (framesReads around) v w) (hab : Maybe R a b) (short : Bool) :
    TurnRel R (give short a v around) (give short b w around) := by
  cases around with
  | nil => exact .stops
  | cons f around =>
    cases f with
    | assign x rest => exact .goes (.stmts (h.write x hab))
    | before x rest u =>
      refine .goes (.value ((h.write x hab).mono fun y hy => ?_))
      simpa only [valueReads, framesReads, frameReads] using hy
    | logical ask right => exact choose_rel hR ask hab (.given hab h.right) (.value h)
    | conditional ask yes no =>
      refine choose_rel hR ask hab (.value (h.mono fun y hy => ?_)) (.value (h.mono fun y hy => ?_)) <;>
        simp only [framesReads, frameReads, List.mem_append] at hy ⊢
      · exact hy.imp_left .inl
      · exact hy.imp_left .inr
    | optional ask x rest =>
      simp only [give]
      split
      · exact .goes (.given hab h.right)
      · exact choose_rel hR ask hab (.value (h.write x hab)) (.given (.some hR.undefined) (h.right.write x hab))
    | init l | update l =>
      refine .goes (.value (h.mono fun y hy => ?_))
      simp only [framesReads, frameReads, loopReads, List.mem_append] at hy ⊢
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl hy
      · exact .inr hy
    | test l =>
      refine choose_rel hR l.ask hab (.stmts (h.mono fun y hy => ?_)) (.stmts h.right)
      simp only [framesReads, frameReads, loopReads, List.mem_append] at hy ⊢
      rcases hy with hy | hy | hy
      · exact .inl (.inr (.inr hy))
      · exact .inl hy
      · exact .inr hy
    | _ => exact .stops

/-! ## What comes next -/

inductive ActRel (R : M.Value → M.Value → Prop) (X : List Nat) : Act M → Act M → Prop where
  | gives {a b v w} (h : Maybe R a b) (hv : VarsRel R X v w) : ActRel R X (.gives a v) (.gives b w)
  | runs {op as bs} (h : Pairs R as bs) : ActRel R X (.runs op as) (.runs op bs)
  | stops : ActRel R X .stops .stops

theorem act_rel (a : Action M.Op) {X : List Nat} {v w : Vars M} (h : VarsRel R (actionReads a ++ X) v w) :
    ActRel R X (a.act Place.decl v) (a.act Place.decl w) := by
  cases a with
  | load x => exact .gives (h x.decl (by simp [actionReads])) h.right
  | store k x y =>
    have hy := h y.decl (by simp [actionReads])
    exact .gives hy (h.right.set _ hy)
  | declare k x => exact .gives (.some hR.undefined) (h.right.set _ (.some hR.undefined))
  | op o args k targets =>
    have := VarsRel.read (args.map Place.decl) h.left
    simp only [Action.act]
    revert this
    generalize v.read (args.map Place.decl) = a, w.read (args.map Place.decl) = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .runs hab

theorem finish_rel (xs : List Nat) {X : List Nat} {v w : Vars M} {x y : M.Value} (h : VarsRel R X v w) (hxy : R x y) :
    R (v.finish x xs).1 (w.finish y xs).1 ∧ VarsRel R X (v.finish x xs).2 (w.finish y xs).2 := by
  cases xs with
  | nil => exact ⟨hxy, h⟩
  | cons z xs =>
    have := hR.parts hxy
    simp only [Vars.finish]
    revert this
    generalize M.parts x = as, M.parts y = bs
    intro this
    cases this with
    | nil => exact ⟨hxy, h.setAll _ .nil⟩
    | cons ha hs => exact ⟨ha, h.setAll _ hs⟩

omit hR in
theorem stmtsReads_append (xs ys : List (Stmt M.Op M.Ask)) : stmtsReads (xs ++ ys) = stmtsReads xs ++ stmtsReads ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stmtsReads, ih, List.append_assoc]

omit hR in
theorem caseBodies_reads (cases : List (Case M.Op M.Ask)) : ∀ x ∈ stmtsReads (cases.flatMap Case.body), x ∈ casesReads cases := by
  induction cases with
  | nil => exact fun x hx => hx
  | cons c cases ih =>
    obtain ⟨t, b⟩ := c
    intro x hx
    simp only [List.flatMap_cons, stmtsReads_append, List.mem_append] at hx
    simp only [casesReads, List.mem_append]
    exact hx.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (ih x h))

omit hR in
/-- What a `switch` goes on with is a part of it. -/
theorem arms_reads (cases : List (Case M.Op M.Ask)) : (∀ x ∈ stmtsReads (Case.default cases), x ∈ casesReads cases) ∧
    ∀ a ∈ Case.arms cases, a.1.decl ∈ casesReads cases ∧ ∀ x ∈ stmtsReads a.2, x ∈ casesReads cases := by
  induction cases with
  | nil => exact ⟨fun x hx => hx, fun a ha => by cases ha⟩
  | cons c cases ih =>
    obtain ⟨t, b⟩ := c
    have all : ∀ x ∈ stmtsReads (b ++ cases.flatMap Case.body), x ∈ casesReads (⟨t, b⟩ :: cases) := fun x hx => by
      simp only [stmtsReads_append, List.mem_append] at hx
      simp only [casesReads, List.mem_append]
      exact hx.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (caseBodies_reads cases x h))
    have more : ∀ x ∈ casesReads cases, x ∈ casesReads (⟨t, b⟩ :: cases) := fun x hx => by
      simp only [casesReads, List.mem_append]; exact .inr (.inr hx)
    cases t with
    | none => exact ⟨all, fun a ha => ⟨more _ (ih.2 a ha).1, fun x hx => more x ((ih.2 a ha).2 x hx)⟩⟩
    | some y =>
      refine ⟨fun x hx => more x (ih.1 x hx), fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨by simp [casesReads], all⟩
      · exact ⟨more _ (ih.2 a ha).1, fun x hx => more x ((ih.2 a ha).2 x hx)⟩

omit hR in
theorem pick_mem {α : Type} (v : Vars M) (ask : M.Ask) (a : M.Value) (otherwise b : α) (arms : List (Nat × α)) (h : v.pick ask a otherwise arms = some b) :
    b = otherwise ∨ ∃ x, (x, b) ∈ arms := by
  induction arms with
  | nil => cases h; exact .inl rfl
  | cons c arms ih =>
    obtain ⟨x, c⟩ := c
    unfold Vars.pick at h
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact .inr ⟨x, List.mem_cons_self⟩
    · exact (ih h).imp_right fun ⟨y, hy⟩ => ⟨y, List.mem_cons_of_mem _ hy⟩

theorem pick_rel {α : Type} (ask : M.Ask) (arms : List (Nat × α)) {v w : Vars M} {a b : M.Value} (h : VarsRel R (arms.map Prod.fst) v w) (hab : R a b) (otherwise : α) :
    v.pick ask a otherwise arms = w.pick ask b otherwise arms := by
  induction arms with
  | nil => rfl
  | cons c arms ih =>
    obtain ⟨x, c⟩ := c
    have hx := h x List.mem_cons_self
    have := ih (h.mono fun y hy => List.mem_cons_of_mem _ hy)
    unfold Vars.pick
    rw [this]
    revert hx
    generalize v x = c, w x = d
    intro hx
    cases hx with
    | none => rfl
    | some hcd => simp only [Option.bind_some, hR.answer ask (.cons hab (.cons hcd .nil))]

omit hR in
theorem labeled_reads (l : Option Label) (around : List (Frame Op Ask)) : framesReads (labeled l around) = framesReads around := by
  unfold labeled
  split <;> rfl

theorem terminal_rel (label : Option Label) (around : List (Frame M.Op M.Ask)) (t : Terminal M.Op M.Ask) {v w : Vars M} (h : VarsRel R (terminalReads t ++ framesReads around) v w) :
    TurnRel R (t.turn label around v) (t.turn label around w) := by
  cases t with
  | «break» l how =>
    have left (label : Option Nat) : TurnRel R (match breaks label around with | some around => .goes (.inside (.stmts []) around v) | none => .stops)
        (match breaks label around with | some around => .goes (.inside (.stmts []) around w) | none => .stops) := by
      cases hb : breaks label around with
      | none => exact .stops
      | some around' => exact .goes (.stmts (h.mono fun x hx => breaks_reads hb x hx))
    cases how with
    | implicit => exact .goes (.stmts h)
    | labeled | unlabeled => exact left _
  | «continue» l how =>
    have left (label : Option Nat) : TurnRel R (match continues label around with | some (loop, around) => .goes (loop.again around v) | none => .stops)
        (match continues label around with | some (loop, around) => .goes (loop.again around w) | none => .stops) := by
      cases hb : continues label around with
      | none => exact .stops
      | some p => exact .goes (again_rel p.1 p.2 (h.mono fun x hx => continues_reads hb x hx))
    cases how with
    | implicit => exact .goes (.stmts h)
    | labeled | unlabeled => exact left _
  | «return» x =>
    have := h x.decl (by simp [terminalReads])
    simp only [Terminal.turn]
    revert this
    generalize v x.decl = a, w x.decl = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .ends (.value hab)
  | throw x =>
    have := h x.decl (by simp [terminalReads])
    simp only [Terminal.turn]
    cases hc : catches around with
    | some p => exact .goes (.stmts ((h.mono fun y hy => List.mem_append_right _ (catches_reads hc y hy)).write p.1 this))
    | none =>
      revert this
      generalize v x.decl = a, w x.decl = b
      intro this
      cases this with
      | none => exact .stops
      | some hab => exact .ends (.thrown hab)
  | switch ask x cases =>
    have := h x.decl (by simp [terminalReads])
    simp only [Terminal.turn]
    revert this
    generalize v x.decl = a, w x.decl = b
    intro this
    cases this with
    | none => exact .stops
    | @some a b hab =>
      simp only [Option.bind_some]
      obtain ⟨hr₁, hr₂⟩ := arms_reads cases
      have hin : ∀ y ∈ casesReads cases, y ∈ terminalReads (Terminal.switch ask x cases) ++ framesReads around := fun y hy => by simp [terminalReads, hy]
      rw [pick_rel hR ask _ (h.mono fun y hy => hin y ?_) hab]
      · cases hp : w.pick ask b (Case.default cases) ((Case.arms cases).map fun (y, body) => (y.decl, body)) with
        | none => exact .stops
        | some body =>
          refine .goes (.stmts (h.mono fun y hy => ?_))
          simp only [framesReads, frameReads, labeled_reads, List.nil_append, List.mem_append] at hy
          rcases hy with hy | hy
          · refine hin y ?_
            rcases pick_mem _ _ _ _ _ _ hp with rfl | ⟨z, hz⟩
            · exact hr₁ y hy
            · obtain ⟨p, hp', e⟩ := List.mem_map.1 hz
              cases e
              exact (hr₂ p hp').2 y hy
          · exact List.mem_append_right _ hy
      · simp only [List.map_map, List.mem_map] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        exact (hr₂ p hp).1
  | doWhile b ask t =>
    refine .goes (.stmts (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inl (.inl hy)
    · exact .inr hy
  | «while» ask t b =>
    refine .goes (.value (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «for» i ask t u b =>
    refine .goes (.value (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, loopReads, terminalReads, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr (.inl hy)))
    · exact .inl (.inr (.inr (.inr hy)))
    · exact .inr hy
  | forOf i ask t b =>
    refine .goes (.value (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr hy))
    · exact .inr hy
  | forIn ask i b =>
    refine .goes (.value (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «if» ask x yes no =>
    have hif : terminalReads (Terminal.if ask x yes no) = x.decl :: (stmtsReads yes ++ stmtsReads (no.getD [])) := by cases no <;> rfl
    rw [hif] at h
    refine choose_rel hR ask (h x.decl (by simp)) (.stmts (h.mono fun y hy => ?_)) (.stmts (h.mono fun y hy => ?_)) <;>
      simp only [labeled_reads, List.mem_append, List.mem_cons] at hy ⊢
    · exact hy.imp_left fun h => .inr (.inl h)
    · exact hy.imp_left fun h => .inr (.inr h)
  | label b =>
    refine .goes (.stmts (h.mono fun y hy => ?_))
    simpa only [framesReads, labeled_reads, terminalReads] using hy
  | «try» b x handler =>
    refine .goes (.stmts (h.mono fun y hy => ?_))
    simp only [framesReads, frameReads, labeled_reads, terminalReads, List.mem_append] at hy ⊢
    rcases hy with hy | hy | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy

/-- From two places with the same code a function goes on alike, when what this code reads goes together. -/
theorem turn_rel {p q : At M} (h : AtRel R p q) : TurnRel R (turn p) (turn q) := by
  cases h with
  | ends h => exact .ends h
  | stops => exact .stops
  | @inside now now' around v w hn h =>
    cases hn with
    | given hab => exact give_rel hR around h hab _
    | @stmts ss => cases ss with
      | nil => exact done_rel hR around h
      | cons s rest => cases s with
        | instr i =>
          refine .goes (.value (h.mono fun y hy => ?_))
          obtain ⟨_, _, _, _⟩ := i
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, instrReads, List.append_assoc] using hy
        | scope s body =>
          refine .goes (.stmts (h.mono fun y hy => ?_))
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
        | prunedScope s body =>
          refine .goes (.stmts (h.mono fun y hy => ?_))
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
        | terminal t label id loc =>
          refine terminal_rel hR label (.stmts rest :: around) t (h.mono fun y hy => ?_)
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
    | @value u => cases u with
      | action a =>
        have := act_rel hR a (X := framesReads around) h
        unfold turn
        simp only
        revert this
        generalize a.act Place.decl v = x, a.act Place.decl w = y
        intro this
        cases this with
        | gives hab hv => exact .goes (.given hab hv)
        | runs hab => exact .runs hab
        | stops => exact .stops
      | logical ask l r =>
        refine .goes (.value (h.mono fun y hy => ?_))
        simpa only [nowReads, framesReads, frameReads, valueReads, List.append_assoc] using hy
      | conditional ask t yes no =>
        refine .goes (.value (h.mono fun y hy => ?_))
        simpa only [nowReads, framesReads, frameReads, valueReads, List.append_assoc] using hy
      | sequence is u => cases is with
        | nil => exact .goes (.value h)
        | cons i is =>
          refine .goes (.value (h.mono fun y hy => ?_))
          obtain ⟨_, _, _, _⟩ := i
          simpa only [nowReads, framesReads, frameReads, valueReads, instrsReads, instrReads, List.append_assoc] using hy
      | optional o ask obj rest =>
        refine .goes (.value (h.mono fun y hy => ?_))
        obtain ⟨_, _, _, _⟩ := obj
        simpa only [nowReads, framesReads, frameReads, valueReads, instrReads, List.append_assoc] using hy

/-- The same when an instruction has ended for both. -/
theorem after_rel {p q : At M} (h : AtRel R p q) {d e : End M.Value} (he : End.Alike R d e) : AtRel R (after p d) (after q e) := by
  cases h with
  | ends | stops => cases he <;> exact .stops
  | @inside now now' around v w hn h =>
    cases hn with
    | stmts | given => cases he <;> exact .stops
    | @value u => cases u with
      | action a =>
        cases he with
        | @thrown x y hab =>
          show AtRel R (match catches around with | some (x', handler, around) => .inside (.stmts handler) around (write v x' x) | none => .ends (.thrown x))
            (match catches around with | some (x', handler, around) => .inside (.stmts handler) around (write w x' y) | none => .ends (.thrown y))
          cases hc : catches around with
          | some p => exact .stmts ((h.right.mono fun y hy => catches_reads hc y hy).write p.1 (.some hab))
          | none => exact .ends (.thrown hab)
        | value hab =>
          obtain ⟨h₁, h₂⟩ := finish_rel hR (a.targets.map Place.decl) h.right hab
          exact .given (.some h₁) h₂
      | _ => cases he <;> exact .stops

end

end ReactCompiler.Blocks
