import ReactCompiler.Blocks.Check

/-!
# What the check has seen of the code that is left

While a function runs, each piece of code that is left was seen by the check, at some site (`Typed`). `turn_typed` and `after_typed` say that this stays so, and that each variable has a
value that the guide allows for it.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} (G : Guide) (role : Action M.Op → Role) (blocks all : List Nat)

/-! ## At a place -/

/-- The regions of the code in a frame, and of its site. -/
def frameRegions {Op Ask : Type} : Frame Op Ask → List Nat
  | .stmts rest | .assign _ rest => stmtsRegions rest
  | .try _ h => stmtsRegions h
  | .init l | .test l | .body l | .update l => stmtsRegions l.body
  | _ => []

/-- The regions that are not over when what runs now is done. Each frame has its site. -/
def laterRegions {Op Ask : Type} : List Site → List (Frame Op Ask) → List Nat
  | here :: sites, f :: around => here.region :: frameRegions f ++ laterRegions sites around
  | _, _ => []

/-- The regions that were not over when the block began in which this is. -/
def openRegions {Op Ask : Type} : List Site → List (Frame Op Ask) → List Nat
  | _ :: sites, .scope _ :: around => laterRegions sites around
  | _ :: sites, _ :: around => openRegions sites around
  | _, _ => []

/-- Code in a block is at the site of the block, and other code at one that is in no block. -/
def SiteIn {Op Ask : Type} (here : Site) (sites : List Site) (around : List (Frame Op Ask)) : Prop := match openBlocks around with
  | [] => here.block = false
  | s :: _ => here.block = true ∧ here.region = s.id ∧ ∀ b ∈ openRegions sites around, b ∈ here.open_

/-- A value that reaches these regions can go where it goes from here. -/
def Takes (r : List Nat) : List Site → List (Frame M.Op M.Ask) → Prop
  | here :: _, .assign x _ :: _ | here :: _, .before x _ _ :: _ | here :: _, .optional _ x _ :: _ => lvalueOK G here r x = true
  | _ :: sites, .logical _ _ :: around => Takes r sites around
  | _, _ => True

def FrameOK (here : Site) (later reads : List Nat) (sites : List Site) (around : List (Frame M.Op M.Ask)) : Frame M.Op M.Ask → Prop
  | .stmts rest | .assign _ rest => stmtsOK G role blocks all here later reads rest = true
  | .before _ rest v => instrsOK G role here blocks rest = true ∧ valueOK G role here blocks v = true ∧ Takes G (valueReach G role here v) sites around
  | .logical _ r | .optional _ _ r => valueOK G role here blocks r = true ∧ Takes G (valueReach G role here r) sites around
  | .conditional _ y n => (valueOK G role here blocks y = true ∧ Takes G (valueReach G role here y) sites around) ∧
      valueOK G role here blocks n = true ∧ Takes G (valueReach G role here n) sites around
  | .init l | .test l | .body l | .update l => valueOK G role here blocks l.test = true ∧ (∀ u, l.update = some u → valueOK G role here blocks u = true) ∧
      stmtsOK G role blocks all here later reads l.body = true ∧ stmtsBlocks l.body = []
  | .try x h => stmtsOK G role blocks all here later reads h = true ∧ lvalueOK G here all x = true
  | .label _ | .switch => True
  | .scope _ => here.block = false

/-- The check has seen what is around. -/
def AroundOK : List Site → List (Frame M.Op M.Ask) → Prop
  | here :: sites, f :: around => (∃ later reads, (∀ b ∈ laterRegions sites around, b ∈ later) ∧ (∀ x ∈ framesReads around, x ∈ reads) ∧
      FrameOK G role blocks all here later reads sites around f) ∧ AroundOK sites around ∧ SiteIn here sites around
  | [], [] => True
  | _, _ => False

def NowOK (here : Site) (sites : List Site) (around : List (Frame M.Op M.Ask)) : Tree.Now M → Prop
  | .stmts ss => ∃ later reads, (∀ b ∈ laterRegions sites around, b ∈ later) ∧ (∀ x ∈ framesReads around, x ∈ reads) ∧ stmtsOK G role blocks all here later reads ss = true
  | .value v => valueOK G role here blocks v = true ∧ Takes G (valueReach G role here v) sites around
  | .given short a => short = true → a = some M.undefined

/-- The check has seen the code that is left at a place: `here` is the site of what runs now, and `sites` are those of what is around it. -/
def Typed (here : Site) (sites : List Site) (now : Tree.Now M) (around : List (Frame M.Op M.Ask)) : Prop :=
  NowOK G role blocks all here sites around now ∧ AroundOK G role blocks all sites around ∧ SiteIn here sites around

/-- Code with one frame more around it is at the same site. -/
theorem SiteIn.push {Op Ask : Type} {here σ : Site} {sites : List Site} {around : List (Frame Op Ask)} (h : SiteIn here sites around) {f : Frame Op Ask}
    (hf : ∀ s, f ≠ .scope s) : SiteIn here (σ :: sites) (f :: around) := by
  have h₁ : openBlocks (f :: around) = openBlocks around := by cases f <;> first | rfl | exact absurd rfl (hf _)
  have h₂ : openRegions (σ :: sites) (f :: around) = openRegions sites around := by cases f <;> first | rfl | exact absurd rfl (hf _)
  unfold SiteIn at h ⊢
  rw [h₁, h₂]
  exact h

theorem SiteIn.free {Op Ask : Type} {here : Site} {sites : List Site} {around : List (Frame Op Ask)} (h : SiteIn here sites around) (hb : here.block = false) : openBlocks around = [] := by
  unfold SiteIn at h
  split at h
  · assumption
  · rw [hb] at h; cases h.1

/-! ## More is allowed -/

variable {G role blocks all}

theorem within_iff {xs ys : List Nat} : within xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  simp only [within, List.all_eq_true, List.contains_iff_mem]

theorem writesOK_less {here : Site} {r r' : List Nat} {x : Nat} (h : writesOK G here r x = true) (hr : ∀ b ∈ r', b ∈ r) : writesOK G here r' x = true := by
  simp only [writesOK, Bool.and_eq_true, within_iff] at h ⊢
  exact ⟨fun b hb => h.1 b (hr b hb), h.2⟩

theorem lvalueOK_less {here : Site} {r r' : List Nat} {x : Option Place} (h : lvalueOK G here r x = true) (hr : ∀ b ∈ r', b ∈ r) : lvalueOK G here r' x = true := by
  cases x with
  | none => rfl
  | some x => exact writesOK_less h hr

theorem Takes.less {r r' : List Nat} (hr : ∀ b ∈ r', b ∈ r) : ∀ {sites : List Site} {around : List (Frame M.Op M.Ask)}, Takes G r sites around → Takes G r' sites around
  | [], _, _ => trivial
  | here :: sites, [], _ => trivial
  | here :: sites, f :: around, h => by
    cases f with
    | assign | before | optional => exact lvalueOK_less h hr
    | logical => exact Takes.less (sites := sites) hr h
    | _ => trivial

/-! Fewer regions are open. -/

theorem actionOK_open {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) (a : Action M.Op) (h : actionOK G role here blocks a = true) :
    actionOK G role { here with open_ := o } blocks a = true := by
  cases a with
  | load | store | declare => exact h
  | op op args k targets =>
    simp only [actionOK, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, h.2⟩
    have := h.1.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at this ⊢
    refine this.imp_right fun h b hb => ⟨(h b hb).1.imp_right fun h => ?_, (h b hb).2⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h ⊢
    exact fun hm => h (ho b hm)

mutual
theorem valueReach_open {here : Site} {o : List Nat} : ∀ v : Value M.Op M.Ask, valueReach G role { here with open_ := o } v = valueReach G role here v
  | .action a => by cases a <;> rfl
  | .logical _ l r => by simp only [valueReach, valueReach_open l, valueReach_open r]
  | .conditional _ _ y n => by simp only [valueReach, valueReach_open y, valueReach_open n]
  | .sequence _ v => by simp only [valueReach, valueReach_open v]
  | .optional _ _ i r => by simp only [valueReach, instrReach_open i, valueReach_open r]
theorem instrReach_open {here : Site} {o : List Nat} : ∀ i : Instr M.Op M.Ask, instrReach G role { here with open_ := o } i = instrReach G role here i
  | ⟨_, _, v, _⟩ => by simp only [instrReach, valueReach_open v]
end

theorem lvalueOK_open {here : Site} {o r : List Nat} (x : Option Place) : lvalueOK G { here with open_ := o } r x = lvalueOK G here r x := by cases x <;> rfl

mutual
theorem valueOK_open {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) :
    ∀ v : Value M.Op M.Ask, valueOK G role here blocks v = true → valueOK G role { here with open_ := o } blocks v = true
  | .action a, h => actionOK_open ho a h
  | .logical _ l r, h => by
    simp only [valueOK, Bool.and_eq_true] at h ⊢; exact ⟨valueOK_open ho l h.1, valueOK_open ho r h.2⟩
  | .conditional _ t y n, h => by
    simp only [valueOK, Bool.and_eq_true] at h ⊢; exact ⟨valueOK_open ho t h.1, valueOK_open ho y h.2.1, valueOK_open ho n h.2.2⟩
  | .sequence is v, h => by
    simp only [valueOK, Bool.and_eq_true] at h ⊢; exact ⟨instrsOK_open ho is h.1, valueOK_open ho v h.2⟩
  | .optional _ _ i r, h => by
    simp only [valueOK, Bool.and_eq_true] at h ⊢; exact ⟨instrOK_open ho i h.1, valueOK_open ho r h.2⟩
theorem instrOK_open {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) :
    ∀ i : Instr M.Op M.Ask, instrOK G role here blocks i = true → instrOK G role { here with open_ := o } blocks i = true
  | ⟨_, x, v, _⟩, h => by
    simp only [instrOK, Bool.and_eq_true] at h ⊢
    rw [valueReach_open, lvalueOK_open]
    exact ⟨valueOK_open ho v h.1, h.2⟩
theorem instrsOK_open {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) :
    ∀ is : List (Instr M.Op M.Ask), instrsOK G role here blocks is = true → instrsOK G role { here with open_ := o } blocks is = true
  | [], _ => rfl
  | i :: is, h => by
    simp only [instrsOK, Bool.and_eq_true] at h ⊢; exact ⟨instrOK_open ho i h.1, instrsOK_open ho is h.2⟩
end

/-- There is less after a block, or fewer variables are read there. -/
theorem scopeOK_less {reads reads' : List Nat} (hr : ∀ x ∈ reads', x ∈ reads) {s : Scope M.Ask} {body : List (Stmt M.Op M.Ask)} (h : scopeOK G blocks all reads s body = true) :
    scopeOK G blocks all reads' s body = true := by
  simp only [scopeOK, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, h.2⟩
  have := h.1.1.2
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at this ⊢
  exact fun x hx => (this x hx).imp_left fun h => ⟨h.1, fun hm => h.2 (hr x hm)⟩

theorem mem_more {a b b' : List Nat} (h : ∀ x ∈ b', x ∈ b) : ∀ x ∈ a ++ b', x ∈ a ++ b := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (h x hx)

theorem mem_more' {c : Nat} {a b b' : List Nat} (h : ∀ x ∈ b', x ∈ b) : ∀ x ∈ c :: a ++ b', x ∈ c :: a ++ b := mem_more h

mutual
/-- What the check has seen of some code is also right when less comes after it. -/
theorem stmtOK_less {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) {later later' reads reads' : List Nat} (hl : ∀ b ∈ later', b ∈ later) (hr : ∀ x ∈ reads', x ∈ reads) :
    ∀ s : Stmt M.Op M.Ask, stmtOK G role blocks all here later reads s = true → stmtOK G role blocks all { here with open_ := o } later' reads' s = true
  | .instr i, h => instrOK_open ho i h
  | .terminal t _ _ _, h => terminalOK_less ho hl hr t h
  | .scope s body, h => by
    simp only [stmtOK, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨h.1.1.1, ?_, h.1.1.2.2⟩, scopeOK_less hr h.1.2⟩, stmtsOK_less (here := { region := s.id, block := true, open_ := later }) hl (fun _ h => h) (fun _ h => h) body h.2⟩
    have := h.1.1.2.1
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this ⊢
    exact fun hm => this (hl _ hm)
  | .prunedScope s body, h => by
    simp only [stmtOK] at h ⊢
    split at h
    · next hb => rw [ite_eq_left hb]; exact stmtsOK_less ho hl hr body h
    · next hb =>
      rw [ite_eq_right hb]
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, stmtsOK_less (o := []) (here := { region := s.id }) (fun _ h => h) (fun b hb => ?_) hr body h.2⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hl b hb)
theorem stmtsOK_less {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) {later later' reads reads' : List Nat} (hl : ∀ b ∈ later', b ∈ later) (hr : ∀ x ∈ reads', x ∈ reads) :
    ∀ ss : List (Stmt M.Op M.Ask), stmtsOK G role blocks all here later reads ss = true → stmtsOK G role blocks all { here with open_ := o } later' reads' ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsOK, Bool.and_eq_true] at h ⊢
    exact ⟨stmtOK_less ho (mem_more' hl) (mem_more hr) s h.1, stmtsOK_less ho hl hr ss h.2⟩
theorem terminalOK_less {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) {later later' reads reads' : List Nat} (hl : ∀ b ∈ later', b ∈ later) (hr : ∀ x ∈ reads', x ∈ reads) :
    ∀ t : Terminal M.Op M.Ask, terminalOK G role blocks all here later reads t = true → terminalOK G role blocks all { here with open_ := o } later' reads' t = true
  | .break _ _, _ | .continue _ _, _ | .return _, _ => rfl
  | .throw _, h => h
  | .switch _ _ cases, h => casesOK_less ho hl hr cases h
  | .doWhile b _ t, h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢; exact ⟨valueOK_open ho t h.1, stmtsOK_less ho (fun _ h => h) (fun _ h => h) b h.2⟩
  | .while _ t b, h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢; exact ⟨valueOK_open ho t h.1, stmtsOK_less ho (fun _ h => h) (fun _ h => h) b h.2⟩
  | .for i _ t u b, h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨valueOK_open ho i h.1.1.1, valueOK_open ho t h.1.1.2⟩, ?_⟩, stmtsOK_less ho (fun _ h => h) (fun _ h => h) b h.2⟩
    cases u with
    | none => rfl
    | some u => exact valueOK_open ho u h.1.2
  | .forOf i _ t b, h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢
    exact ⟨⟨valueOK_open ho i h.1.1, valueOK_open ho t h.1.2⟩, stmtsOK_less ho (fun _ h => h) (fun _ h => h) b h.2⟩
  | .forIn _ i b, h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢; exact ⟨valueOK_open ho i h.1, stmtsOK_less ho (fun _ h => h) (fun _ h => h) b h.2⟩
  | .if _ _ y n, h => by
    cases n with
    | none => simp only [terminalOK, Bool.and_eq_true] at h ⊢; exact ⟨stmtsOK_less ho hl hr y h.1, trivial⟩
    | some n => simp only [terminalOK, Bool.and_eq_true] at h ⊢; exact ⟨stmtsOK_less ho hl hr y h.1, stmtsOK_less ho hl hr n h.2⟩
  | .label b, h => stmtsOK_less ho hl hr b h
  | .try b x h', h => by
    simp only [terminalOK, Bool.and_eq_true] at h ⊢
    exact ⟨⟨stmtsOK_less ho (mem_more' hl) (mem_more hr) b h.1.1, by rw [lvalueOK_open]; exact h.1.2⟩, stmtsOK_less ho hl hr h' h.2⟩
theorem casesOK_less {here : Site} {o : List Nat} (ho : ∀ b ∈ o, b ∈ here.open_) {later later' reads reads' : List Nat} (hl : ∀ b ∈ later', b ∈ later) (hr : ∀ x ∈ reads', x ∈ reads) :
    ∀ cs : List (Case M.Op M.Ask), casesOK G role blocks all here later reads cs = true → casesOK G role blocks all { here with open_ := o } later' reads' cs = true
  | [], _ => rfl
  | ⟨_, b⟩ :: cs, h => by
    simp only [casesOK, Bool.and_eq_true] at h ⊢
    exact ⟨stmtsOK_less ho (mem_more' hl) (mem_more hr) b h.1, casesOK_less ho hl hr cs h.2⟩
end

/-- The same at the same site. -/
theorem stmtsOK_later {here : Site} {later later' reads reads' : List Nat} (hl : ∀ b ∈ later', b ∈ later) (hr : ∀ x ∈ reads', x ∈ reads) {ss : List (Stmt M.Op M.Ask)}
    (h : stmtsOK G role blocks all here later reads ss = true) : stmtsOK G role blocks all here later' reads' ss = true :=
  stmtsOK_less (o := here.open_) (fun _ h => h) hl hr ss h

/-! ## Code without blocks -/

mutual
/-- When there is no block in some code, it makes no difference what comes after it. -/
theorem stmtOK_any {here : Site} (later later' reads reads' : List Nat) :
    ∀ s : Stmt M.Op M.Ask, stmtBlocks s = [] → stmtOK G role blocks all here later reads s = stmtOK G role blocks all here later' reads' s
  | .instr _, _ => rfl
  | .terminal t _ _ _, h => terminalOK_any later later' reads reads' t h
  | .scope s body, h => by cases h
  | .prunedScope s body, h => by
    simp only [stmtOK]
    rw [stmtsOK_any later later' reads reads' body h, stmtsOK_any (here.region :: later) (here.region :: later') reads reads' body h]
theorem stmtsOK_any {here : Site} (later later' reads reads' : List Nat) :
    ∀ ss : List (Stmt M.Op M.Ask), stmtsBlocks ss = [] → stmtsOK G role blocks all here later reads ss = stmtsOK G role blocks all here later' reads' ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsBlocks, List.append_eq_nil_iff] at h
    simp only [stmtsOK]
    rw [stmtOK_any _ (here.region :: stmtsRegions ss ++ later') _ (stmtsReads ss ++ reads') s h.1, stmtsOK_any later later' reads reads' ss h.2]
theorem terminalOK_any {here : Site} (later later' reads reads' : List Nat) :
    ∀ t : Terminal M.Op M.Ask, terminalBlocks t = [] → terminalOK G role blocks all here later reads t = terminalOK G role blocks all here later' reads' t
  | .break _ _, _ | .continue _ _, _ | .return _, _ | .throw _, _ | .doWhile _ _ _, _ | .while _ _ _, _ | .for _ _ _ _ _, _ | .forOf _ _ _ _, _ | .forIn _ _ _, _ => rfl
  | .switch _ _ cases, h => casesOK_any later later' reads reads' cases h
  | .if _ _ y n, h => by
    cases n with
    | none =>
      simp only [terminalBlocks, List.append_nil] at h
      simp only [terminalOK]; rw [stmtsOK_any later later' reads reads' y h]
    | some n =>
      simp only [terminalBlocks, List.append_eq_nil_iff] at h
      simp only [terminalOK]; rw [stmtsOK_any later later' reads reads' y h.1, stmtsOK_any later later' reads reads' n h.2]
  | .label b, h => stmtsOK_any later later' reads reads' b h
  | .try b x h', h => by
    simp only [terminalBlocks, List.append_eq_nil_iff] at h
    simp only [terminalOK]
    rw [stmtsOK_any _ (here.region :: stmtsRegions h' ++ later') _ (stmtsReads h' ++ reads') b h.1, stmtsOK_any later later' reads reads' h' h.2]
theorem casesOK_any {here : Site} (later later' reads reads' : List Nat) :
    ∀ cs : List (Case M.Op M.Ask), casesBlocks cs = [] → casesOK G role blocks all here later reads cs = casesOK G role blocks all here later' reads' cs
  | [], _ => rfl
  | ⟨_, b⟩ :: cs, h => by
    simp only [casesBlocks, List.append_eq_nil_iff] at h
    simp only [casesOK]
    rw [stmtsOK_any _ (here.region :: casesRegions cs ++ later') _ (casesReads cs ++ reads') b h.1, casesOK_any later later' reads reads' cs h.2]
end

theorem stmtsRegions_append {Op Ask : Type} (xs ys : List (Stmt Op Ask)) : stmtsRegions (xs ++ ys) = stmtsRegions xs ++ stmtsRegions ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stmtsRegions, ih, List.append_assoc]

theorem cases_regions {Op Ask : Type} (cases : List (Case Op Ask)) : stmtsRegions (cases.flatMap Case.body) = casesRegions cases := by
  induction cases with
  | nil => rfl
  | cons c cases ih => obtain ⟨t, b⟩ := c; simp only [List.flatMap_cons, stmtsRegions_append, casesRegions, ih]

/-- One piece of code after another. -/
theorem stmtsOK_append {here : Site} {later reads : List Nat} (xs ys : List (Stmt M.Op M.Ask)) (h : stmtsOK G role blocks all here (here.region :: stmtsRegions ys ++ later) (stmtsReads ys ++ reads) xs = true)
    (h' : stmtsOK G role blocks all here later reads ys = true) : stmtsOK G role blocks all here later reads (xs ++ ys) = true := by
  induction xs with
  | nil => exact h'
  | cons x xs ih =>
    simp only [stmtsOK, Bool.and_eq_true] at h
    simp only [List.cons_append, stmtsOK, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    have := stmtOK_less (o := here.open_) (fun _ h => h) (later' := here.region :: stmtsRegions (xs ++ ys) ++ later) (reads' := stmtsReads (xs ++ ys) ++ reads) (fun b hb => ?_) (fun b hb => ?_) x h.1
    · exact this
    · simp only [stmtsRegions_append, List.mem_cons, List.cons_append, List.mem_append] at hb ⊢
      rcases hb with hb | (hb | hb) | hb
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr (.inr (.inl hb)))
      · exact .inr (.inr (.inr (.inr hb)))
    · simp only [stmtsReads_append, List.mem_append] at hb ⊢
      rcases hb with (hb | hb) | hb
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr hb)

end ReactCompiler.Blocks
