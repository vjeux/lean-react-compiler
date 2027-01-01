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

def nowReads : Tree.Now Op Ask → List Nat
  | .stmts rest => stmtsReads rest
  | .value v => valueReads v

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

/-- Places with the same code, where the variables that it reads go together. -/
inductive AtRel (R : M.Value → M.Value → Prop) : At M → At M → Prop where
  | inside {now around v w} (h : VarsRel R (nowReads now ++ framesReads around) v w) : AtRel R (.inside now around v) (.inside now around w)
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

theorem VarsRel.write (h : VarsRel R X v w) (x : Option Place) {a b : M.Value} (hab : R a b) : VarsRel R X (Tree.write v x a) (Tree.write w x b) := by
  cases x with
  | none => exact h
  | some x => exact h.set _ (.some hab)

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

section
variable {R : M.Value → M.Value → Prop} (hR : Agrees R)
include hR

theorem answer_one (a : M.Ask) {x y : M.Value} (h : R x y) : M.answer a [x] = M.answer a [y] := hR.answer a (.cons h .nil)

omit hR in
theorem again_rel (l : Loop M.Op M.Ask) (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (loopReads l ++ framesReads around) v w) :
    AtRel R (l.again around v) (l.again around w) := by
  unfold Loop.again
  split
  · next u hu =>
    refine .inside (h.mono fun x hx => ?_)
    simp only [nowReads, framesReads, frameReads, loopReads, hu, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inr (.inl hx))
    · exact .inl hx
    · exact .inr hx
  · next hu =>
    refine .inside (h.mono fun x hx => ?_)
    simp only [nowReads, framesReads, frameReads, loopReads, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl hx
    · exact .inr hx

theorem done_rel (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (framesReads around) v w) : AtRel R (done v around) (done w around) := by
  induction around with
  | nil => exact .ends (.value hR.undefined)
  | cons f around ih =>
    have rest : AtRel R (done v around) (done w around) := ih h.right
    cases f with
    | stmts rest => exact .inside h
    | body l => exact again_rel l around h
    | label _ | switch | «try» _ _ => exact rest
    | scope s =>
      unfold done
      have hs := h.left
      simp only [frameReads, scopeReads] at hs
      split
      · exact rest
      · next r hr =>
        rw [hr] at hs
        have ht := hs r.test.decl (by simp)
        have hv := hs r.value.decl (by simp)
        revert ht
        generalize v r.test.decl = a, w r.test.decl = b
        intro ht
        cases ht with
        | none => exact .stops
        | some ht =>
          simp only [answer_one hR r.ask ht]
          split
          · revert hv
            generalize v r.value.decl = a, w r.value.decl = b
            intro hv
            cases hv with
            | none => exact .stops
            | some hv => exact .ends (.value hv)
          · exact rest
    | _ => exact .stops

theorem give_rel (around : List (Frame M.Op M.Ask)) {v w : Vars M} {a b : M.Value} (h : VarsRel R (framesReads around) v w) (hab : R a b) (short : Bool) :
    AtRel R (give short a v around) (give short b w around) := by
  induction around generalizing v w a b short with
  | nil => exact .stops
  | cons f around ih =>
    cases f with
    | assign x rest => exact .inside (h.write x hab)
    | before x rest u =>
      refine .inside ((h.write x hab).mono fun y hy => ?_)
      simpa only [nowReads, valueReads, framesReads, frameReads] using hy
    | logical ask right =>
      unfold give
      rw [answer_one hR ask hab]
      split
      · exact ih h.right hab false
      · exact .inside h
    | conditional ask yes no =>
      unfold give
      rw [answer_one hR ask hab]
      refine .inside (h.mono fun y hy => ?_)
      simp only [nowReads, framesReads, frameReads, List.mem_append] at hy ⊢
      split at hy
      · rcases hy with hy | hy
        · exact .inl (.inl hy)
        · exact .inr hy
      · rcases hy with hy | hy
        · exact .inl (.inr hy)
        · exact .inr hy
    | optional ask x rest =>
      unfold give
      split
      · exact ih h.right hab true
      · rw [answer_one hR ask hab]
        split
        · exact .inside (h.write x hab)
        · exact ih (h.right.write x hab) hR.undefined true
    | init l | update l =>
      refine .inside (h.mono fun y hy => ?_)
      simp only [nowReads, framesReads, frameReads, loopReads, List.mem_append] at hy ⊢
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl hy
      · exact .inr hy
    | test l =>
      unfold give
      rw [answer_one hR l.ask hab]
      split
      · refine .inside (h.mono fun y hy => ?_)
        simp only [nowReads, framesReads, frameReads, loopReads, List.mem_append] at hy ⊢
        rcases hy with hy | hy | hy
        · exact .inl (.inr (.inr hy))
        · exact .inl hy
        · exact .inr hy
      · exact done_rel hR around h.right
    | _ => exact .stops

omit hR in
theorem throws_rel (around : List (Frame M.Op M.Ask)) {v w : Vars M} {a b : M.Value} (h : VarsRel R (framesReads around) v w) (hab : R a b) :
    AtRel R (throws a v around) (throws b w around) := by
  induction around with
  | nil => exact .ends (.thrown hab)
  | cons f around ih =>
    cases f with
    | «try» x handler => exact .inside (h.write x hab)
    | _ => exact ih h.right

theorem breaks_rel (label : Option Nat) (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (framesReads around) v w) :
    AtRel R (breaks label v around) (breaks label w around) := by
  induction around with
  | nil => exact .stops
  | cons f around ih =>
    cases f with
    | label l | switch | body l =>
      unfold breaks
      split
      · exact done_rel hR around h.right
      · exact ih h.right
    | _ => exact ih h.right

omit hR in
theorem continues_rel (label : Option Nat) (around : List (Frame M.Op M.Ask)) {v w : Vars M} (h : VarsRel R (framesReads around) v w) :
    AtRel R (continues label v around) (continues label w around) := by
  induction around with
  | nil => exact .stops
  | cons f around ih =>
    cases f with
    | body l =>
      unfold continues
      split
      · exact again_rel l around h
      · exact ih h.right
    | _ => exact ih h.right

/-! ## What comes next -/

inductive ActRel (R : M.Value → M.Value → Prop) (X : List Nat) : Act M → Act M → Prop where
  | gives {a b v w} (h : R a b) (hv : VarsRel R X v w) : ActRel R X (.gives a v) (.gives b w)
  | runs {op as bs} (h : Pairs R as bs) : ActRel R X (.runs op as) (.runs op bs)
  | stops : ActRel R X .stops .stops

theorem act_rel (a : Action M.Op) {X : List Nat} {v w : Vars M} (h : VarsRel R (actionReads a ++ X) v w) :
    ActRel R X (a.act Place.decl v) (a.act Place.decl w) := by
  cases a with
  | load x =>
    have := h x.decl (by simp [actionReads])
    simp only [Action.act]
    revert this
    generalize v x.decl = a, w x.decl = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .gives hab h.right
  | store k x y =>
    have := h y.decl (by simp [actionReads])
    simp only [Action.act]
    revert this
    generalize v y.decl = a, w y.decl = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .gives hab (h.right.set _ (.some hab))
  | declare k x => exact .gives hR.undefined (h.right.set _ (.some hR.undefined))
  | op o args k targets =>
    have := VarsRel.read (args.map Place.decl) h.left
    simp only [Action.act]
    revert this
    generalize v.read (args.map Place.decl) = a, w.read (args.map Place.decl) = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .runs hab

theorem finish_rel (a : Action M.Op) {X : List Nat} {v w : Vars M} {x y : M.Value} (h : VarsRel R X v w) (hxy : R x y) :
    R (a.finish Place.decl v x).1 (a.finish Place.decl w y).1 ∧ VarsRel R X (a.finish Place.decl v x).2 (a.finish Place.decl w y).2 := by
  unfold Action.finish
  split
  · next x₁ xs =>
    have := hR.parts hxy
    revert this
    generalize M.parts x = as, M.parts y = bs
    intro this
    cases this with
    | nil => exact ⟨hxy, h⟩
    | cons ha hs => exact ⟨ha, h.setAll _ hs⟩
  · exact ⟨hxy, h⟩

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

theorem pick_rel (ask : M.Ask) (cases : List (Case M.Op M.Ask)) {v w : Vars M} {a b : M.Value} (h : VarsRel R (casesReads cases) v w) (hab : R a b)
    (otherwise : List (Stmt M.Op M.Ask)) : pick v ask a otherwise cases = pick w ask b otherwise cases ∧
      ∀ body, pick v ask a otherwise cases = some body → ∀ x ∈ stmtsReads body, x ∈ stmtsReads otherwise ∨ x ∈ casesReads cases := by
  induction cases generalizing otherwise with
  | nil => exact ⟨rfl, fun body hb => by cases hb; exact fun x hx => .inl hx⟩
  | cons c cases ih =>
    obtain ⟨t, b'⟩ := c
    have hrest : VarsRel R (casesReads cases) v w := h.right.right
    have later : ∀ x ∈ stmtsReads (b' ++ cases.flatMap Case.body), x ∈ casesReads (⟨t, b'⟩ :: cases) := fun x hx => by
      simp only [stmtsReads_append, List.mem_append] at hx
      simp only [casesReads, List.mem_append]
      exact hx.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (caseBodies_reads cases x h))
    have more : ∀ x ∈ casesReads cases, x ∈ casesReads (⟨t, b'⟩ :: cases) := fun x hx => by
      simp only [casesReads, List.mem_append]; exact .inr (.inr hx)
    cases t with
    | none =>
      obtain ⟨e, hr⟩ := ih hrest (b' ++ cases.flatMap Case.body)
      exact ⟨e, fun body hb x hx => .inr ((hr body hb x hx).elim (later x) (more x))⟩
    | some x =>
      have hx := h x.decl (by simp [casesReads])
      obtain ⟨e, hr⟩ := ih hrest otherwise
      unfold pick
      revert hx
      generalize v x.decl = c, w x.decl = d
      intro hx
      cases hx with
      | none => exact ⟨rfl, fun body hb => by cases hb⟩
      | some hcd =>
        simp only [Option.bind_some, hR.answer ask (.cons hab (.cons hcd .nil)), e, true_and]
        intro body hb x hx
        split at hb
        · cases hb; exact .inr (later x hx)
        · exact (hr body (e.trans hb) x hx).imp_right (more x)

omit hR in
theorem labeled_reads (l : Option Label) (around : List (Frame M.Op M.Ask)) : framesReads (labeled l around) = framesReads around := by
  unfold labeled
  split <;> rfl

theorem terminal_rel (label : Option Label) (around : List (Frame M.Op M.Ask)) (t : Terminal M.Op M.Ask) {v w : Vars M} (h : VarsRel R (terminalReads t ++ framesReads around) v w) :
    TurnRel R (t.turn label around v) (t.turn label around w) := by
  cases t with
  | «break» l how => cases how with
    | implicit => exact .goes (done_rel hR around h)
    | labeled | unlabeled => exact .goes (breaks_rel hR _ around h)
  | «continue» l how => cases how with
    | implicit => exact .goes (done_rel hR around h)
    | labeled | unlabeled => exact .goes (continues_rel _ around h)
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
    revert this
    generalize v x.decl = a, w x.decl = b
    intro this
    cases this with
    | none => exact .stops
    | some hab => exact .goes (throws_rel around h.right hab)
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
      obtain ⟨e, hr⟩ := pick_rel hR ask cases (h.mono fun y hy => by simp [terminalReads, hy]) hab []
      rw [e] at hr ⊢
      cases hp : pick w ask b [] cases with
      | none => exact .stops
      | some body =>
        refine .goes (.inside (h.mono fun y hy => ?_))
        simp only [nowReads, framesReads, frameReads, labeled_reads, List.nil_append, List.mem_append, terminalReads, List.mem_cons] at hy ⊢
        rcases hy with hy | hy
        · rcases hr body hp y hy with hy | hy
          · cases hy
          · exact .inl (.inr hy)
        · exact .inr hy
  | doWhile b ask t =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inl (.inl hy)
    · exact .inr hy
  | «while» ask t b =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «for» i ask t u b =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, loopReads, terminalReads, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr (.inl hy)))
    · exact .inl (.inr (.inr (.inr hy)))
    · exact .inr hy
  | forOf i ask t b =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr (.inl hy))
    · exact .inl (.inr (.inr hy))
    · exact .inr hy
  | forIn ask i b =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, loopReads, terminalReads, List.nil_append, List.mem_append] at hy ⊢
    rcases hy with hy | (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy
  | «if» ask x yes no =>
    have hif : terminalReads (Terminal.if ask x yes no) = x.decl :: (stmtsReads yes ++ stmtsReads (no.getD [])) := by cases no <;> rfl
    rw [hif] at h
    have := h x.decl (by simp)
    simp only [Terminal.turn]
    revert this
    generalize v x.decl = a, w x.decl = b
    intro this
    cases this with
    | none => exact .stops
    | some hab =>
      simp only [answer_one hR ask hab]
      refine .goes (.inside (h.mono fun y hy => ?_))
      simp only [nowReads, labeled_reads, List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | hy
      · split at hy
        · exact .inl (.inr (.inl hy))
        · exact .inl (.inr (.inr hy))
      · exact .inr hy
  | label b =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simpa only [nowReads, framesReads, labeled_reads, terminalReads] using hy
  | «try» b x handler =>
    refine .goes (.inside (h.mono fun y hy => ?_))
    simp only [nowReads, framesReads, frameReads, labeled_reads, terminalReads, List.mem_append] at hy ⊢
    rcases hy with hy | hy | hy
    · exact .inl (.inl hy)
    · exact .inl (.inr hy)
    · exact .inr hy

/-- From two places with the same code a function goes on alike, when what this code reads goes together. -/
theorem turn_rel {p q : At M} (h : AtRel R p q) : TurnRel R (turn p) (turn q) := by
  cases h with
  | ends h => exact .ends h
  | stops => exact .stops
  | @inside now around v w h =>
    cases now with
    | stmts ss => cases ss with
      | nil => exact .goes (done_rel hR around h)
      | cons s rest => cases s with
        | instr i =>
          refine .goes (.inside (h.mono fun y hy => ?_))
          obtain ⟨_, _, _, _⟩ := i
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, instrReads, List.append_assoc] using hy
        | scope s body =>
          refine .goes (.inside (h.mono fun y hy => ?_))
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
        | prunedScope s body =>
          refine .goes (.inside (h.mono fun y hy => ?_))
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
        | terminal t label id loc =>
          refine terminal_rel hR label (.stmts rest :: around) t (h.mono fun y hy => ?_)
          simpa only [nowReads, framesReads, frameReads, stmtsReads, stmtReads, List.append_assoc] using hy
    | value u => cases u with
      | action a =>
        have := act_rel hR a (X := framesReads around) h
        unfold turn
        simp only
        revert this
        generalize a.act Place.decl v = x, a.act Place.decl w = y
        intro this
        cases this with
        | gives hab hv => exact .goes (give_rel hR around hv hab false)
        | runs hab => exact .runs hab
        | stops => exact .stops
      | logical ask l r =>
        refine .goes (.inside (h.mono fun y hy => ?_))
        simpa only [nowReads, framesReads, frameReads, valueReads, List.append_assoc] using hy
      | conditional ask t yes no =>
        refine .goes (.inside (h.mono fun y hy => ?_))
        simpa only [nowReads, framesReads, frameReads, valueReads, List.append_assoc] using hy
      | sequence is u => cases is with
        | nil => exact .goes (.inside h)
        | cons i is =>
          refine .goes (.inside (h.mono fun y hy => ?_))
          obtain ⟨_, _, _, _⟩ := i
          simpa only [nowReads, framesReads, frameReads, valueReads, instrsReads, instrReads, List.append_assoc] using hy
      | optional o ask obj rest =>
        refine .goes (.inside (h.mono fun y hy => ?_))
        obtain ⟨_, _, _, _⟩ := obj
        simpa only [nowReads, framesReads, frameReads, valueReads, instrReads, List.append_assoc] using hy

/-- The same when an instruction has ended for both. -/
theorem after_rel {p q : At M} (h : AtRel R p q) {d e : End M.Value} (he : End.Alike R d e) : AtRel R (after p d) (after q e) := by
  cases h with
  | ends | stops => cases he <;> exact .stops
  | @inside now around v w h =>
    cases now with
    | stmts => cases he <;> exact .stops
    | value u => cases u with
      | action a =>
        cases he with
        | thrown hab => exact throws_rel around h.right hab
        | value hab =>
          obtain ⟨h₁, h₂⟩ := finish_rel hR a h.right hab
          exact give_rel hR around h₂ h₁ false
      | _ => cases he <;> exact .stops

end

end ReactCompiler.Blocks
