import ReactCompiler.Blocks.Typed

/-!
# A turn of code that the check has seen

Each variable has a value that the guide allows for it, and the code that is left was seen by the check. After a turn of the function that is still so (`turn_typed`, `after_typed`), and no
region begins that wasn't in the code.
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {G : Guide M.Op M.Ask} {role : Action M.Op → Role} {blocks all : List Nat}

/-- `R r v`: from the value `v` one reaches only objects of the regions `r`, and those that belong to none. -/
structure Allows (R : List Nat → M.Value → Prop) : Prop where
  more : ∀ {r r' v}, (∀ b ∈ r, b ∈ r') → R r v → R r' v
  undefined : ∀ r, R r M.undefined
  parts : ∀ {r v u}, R r v → u ∈ M.parts v → R r u

/-- Each variable has a value that the guide allows for it, and if it belongs to a block, then that has begun (`H`). -/
def VarsOK (G : Guide M.Op M.Ask) (R : List Nat → M.Value → Prop) (H : Nat → Prop) (v : Vars M) : Prop := ∀ x a, v x = some a → R (G.has x) a ∧ ∀ b, G.home x = some b → H b

variable (G role blocks all) in
/-- The check has seen the code that is left, and the values are what the guide allows. -/
def PlaceOK (R : List Nat → M.Value → Prop) (H : Nat → Prop) (here : Site) (sites : List Site) : At M → Prop
  | .inside now around v => Typed G role blocks all here sites now around ∧ VarsOK G R H v ∧ ∀ short a, now = .given short (some a) → ∃ r, Takes G r sites around ∧ R r a
  | _ => True

/-- The regions of the code that runs now. -/
def nowRegions : Tree.Now M → List Nat
  | .stmts ss => stmtsRegions ss
  | _ => []

def placeRegions (here : Site) (sites : List Site) : At M → List Nat
  | .inside now around _ => here.region :: nowRegions now ++ laterRegions sites around
  | _ => []

/-- Where `p` goes on is code that the check has seen, at sites that were there. -/
def GoesOn (G : Guide M.Op M.Ask) (role : Action M.Op → Role) (blocks all : List Nat) (R : List Nat → M.Value → Prop) (H : Nat → Prop) (old : List Site) (regions : List Nat) (p : At M) : Prop :=
  ∃ here sites, PlaceOK G role blocks all R H here sites p ∧ (∀ σ ∈ here :: sites, σ ∈ old) ∧ ∀ b ∈ placeRegions here sites p, b ∈ regions

section
variable {R : List Nat → M.Value → Prop} {H : Nat → Prop} (hR : Allows R)
include hR

theorem VarsOK.set {v : Vars M} (h : VarsOK G R H v) {x : Nat} {a : Option M.Value} {r : List Nat} (ha : ∀ b, a = some b → R r b) (hr : ∀ b ∈ r, b ∈ G.has x)
    (hh : ∀ b, a = some b → ∀ c, G.home x = some c → H c) : VarsOK G R H (v.set x a) := fun y b hb => by
  unfold Vars.set at hb
  split at hb
  · next e => subst e; exact ⟨hR.more hr (ha b hb), hh b hb⟩
  · exact h y b hb

omit hR in
/-- A variable of a block is written only there. -/
theorem writes_home {here : Site} {r : List Nat} {x : Nat} (h : writesOK G here r x = true) (hh : H here.region) : ∀ c, G.home x = some c → H c := fun c hc => by
  simp only [writesOK, hc, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.2 ▸ hh

omit hR in
/-- What is in a variable where it's read. -/
theorem VarsOK.read {v : Vars M} (h : VarsOK G R H v) {x : Place} (hg : x.given = true → ∀ b, v x.decl = some b → R [] b) {b : M.Value} (hb : v x.decl = some b) : R (hasIn G x) b := by
  unfold hasIn
  split
  · next h => exact hg h b hb
  · exact (h _ b hb).1

theorem VarsOK.write {v : Vars M} (h : VarsOK G R H v) {here : Site} (hh : H here.region) {x : Option Place} {a : Option M.Value} {r : List Nat} (ha : ∀ b, a = some b → R r b)
    (hx : lvalueOK G here r x = true) : VarsOK G R H (Tree.write v x a) := by
  cases x with
  | none => exact h
  | some x =>
    have hw := writes_home (H := H) hx hh
    simp only [lvalueOK, writesOK, Bool.and_eq_true, within_iff] at hx
    exact h.set hR ha hx.1 fun _ _ => hw

theorem VarsOK.setAll {here : Site} (hh : H here.region) {r : List Nat} : ∀ (xs : List Nat) (as : List M.Value) {v : Vars M}, VarsOK G R H v → (∀ a ∈ as, R r a) →
    (∀ x ∈ xs, writesOK G here r x = true) → VarsOK G R H (v.setAll xs as)
  | [], _, _, h, _, _ => h
  | x :: xs, as, v, h, ha, hx => by
    unfold Vars.setAll
    have := hx x List.mem_cons_self
    have hw := writes_home (H := H) this hh
    simp only [writesOK, Bool.and_eq_true, within_iff] at this
    refine VarsOK.setAll hh xs as.tail (h.set hR (r := r) (fun b hb => ?_) this.1 fun _ _ => hw) (fun a h => ha a (List.mem_of_mem_tail h)) fun x h => hx x (List.mem_cons_of_mem _ h)
    cases as with
    | nil => cases hb
    | cons a as => cases hb; exact ha _ List.mem_cons_self

omit hR in
theorem choose_ok {ask : M.Ask} {a : Option M.Value} {y n p : At M} {old : List Site} {regions : List Nat} (h : choose ask a y n = .goes p)
    (hy : GoesOn G role blocks all R H old regions y) (hn : GoesOn G role blocks all R H old regions n) : GoesOn G role blocks all R H old regions p := by
  rcases choose_goes h with rfl | rfl
  · exact hy
  · exact hn

omit hR in
/-- What is around goes on. -/
theorem rest_ok {here : Site} {sites : List Site} {around : List (Frame M.Op M.Ask)} {v : Vars M} {old : List Site} {regions : List Nat} (h : AroundOK G role blocks all sites around)
    (hsite : SiteIn here sites around) (hv : VarsOK G R H v) (ho : ∀ σ ∈ here :: sites, σ ∈ old) (hg : ∀ b ∈ here.region :: laterRegions sites around, b ∈ regions) :
    GoesOn G role blocks all R H old regions (.inside (.stmts []) around v) :=
  ⟨here, sites, ⟨⟨⟨laterRegions sites around, framesReads around, fun _ h => h, fun _ h => h, rfl⟩, h, hsite⟩, hv, fun _ _ e => by cases e⟩, ho, hg⟩

omit hR in
theorem value_ok {here : Site} {sites : List Site} {around : List (Frame M.Op M.Ask)} {u : Value M.Op M.Ask} {v : Vars M} {old : List Site} {regions : List Nat}
    (hu : valueOK G role here u = true) (ht : Takes G (valueHas G role here u) sites around) (h : AroundOK G role blocks all sites around)
    (hsite : SiteIn here sites around) (hv : VarsOK G R H v) (ho : ∀ σ ∈ here :: sites, σ ∈ old) (hg : ∀ b ∈ here.region :: laterRegions sites around, b ∈ regions) :
    GoesOn G role blocks all R H old regions (.inside (.value u) around v) :=
  ⟨here, sites, ⟨⟨⟨hu, ht⟩, h, hsite⟩, hv, fun _ _ e => by cases e⟩, ho, hg⟩

omit hR in
theorem again_ok {here : Site} {sites : List Site} {around : List (Frame M.Op M.Ask)} {l : Loop M.Op M.Ask} {v : Vars M} {old : List Site} {regions : List Nat}
    (h : AroundOK G role blocks all (here :: sites) (.body l :: around)) (hv : VarsOK G R H v) (ho : ∀ σ ∈ here :: sites, σ ∈ old)
    (hg : ∀ b ∈ laterRegions (here :: sites) (Frame.body l :: around), b ∈ regions) : GoesOn G role blocks all R H old regions (l.again around v) := by
  obtain ⟨⟨later, reads, hl, hr, hf⟩, ha, hsite⟩ := h
  have hg' : ∀ b ∈ here.region :: laterRegions (here :: sites) (Frame.body l :: around), b ∈ regions := fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hg _ List.mem_cons_self
    · exact hg b hb
  have ho' : ∀ σ ∈ here :: here :: sites, σ ∈ old := fun σ hσ => by
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact ho _ List.mem_cons_self
    · exact ho σ hσ
  unfold Loop.again
  split
  · next u hu => exact value_ok (sites := here :: sites) (hf.2.1 u hu) trivial ⟨⟨later, reads, hl, hr, hf⟩, ha, hsite⟩ (hsite.push nofun) hv ho' hg'
  · next hu => exact value_ok (sites := here :: sites) hf.1 trivial ⟨⟨later, reads, hl, hr, hf⟩, ha, hsite⟩ (hsite.push nofun) hv ho' hg'

omit hR in
theorem done_ok {sites : List Site} {around : List (Frame M.Op M.Ask)} {v : Vars M} (h : AroundOK G role blocks all sites around) (hv : VarsOK G R H v) {p : At M}
    (hp : done v around = .goes p) : GoesOn G role blocks all R H sites (laterRegions sites around) p := by
  cases sites with
  | nil => cases around with
    | nil => cases hp
    | cons => exact h.elim
  | cons here sites => cases around with
    | nil => exact h.elim
    | cons f around =>
      have rest : GoesOn G role blocks all R H (here :: sites) (laterRegions (here :: sites) (f :: around)) (.inside (.stmts []) around v) :=
        rest_ok h.2.1 h.2.2 hv (fun _ h => h) fun b hb => by
          simp only [laterRegions, List.mem_cons, List.cons_append, List.mem_append] at hb ⊢
          exact hb.imp_right .inr
      cases f with
      | stmts ss =>
        cases hp
        obtain ⟨⟨later, reads, hl, hr, hf⟩, ha, hsite⟩ := h
        exact ⟨here, sites, ⟨⟨⟨later, reads, hl, hr, hf⟩, ha, hsite⟩, hv, fun _ _ e => by cases e⟩, fun _ h => h, fun _ h => h⟩
      | body l => cases hp; exact again_ok h hv (fun _ h => h) fun _ h => h
      | label _ | switch | «try» _ _ => cases hp; exact rest
      | scope s =>
        simp only [done] at hp
        cases hs : s.earlyReturn with
        | none => rw [hs] at hp; cases hp; exact rest
        | some r =>
          rw [hs] at hp
          obtain ⟨⟨_, _, _, _, hblock⟩, _⟩ := h
          refine choose_ok hp ⟨here, [], ⟨⟨⟨[], [], fun _ h => h, fun _ h => h, rfl⟩, trivial, hblock⟩, hv, fun _ _ e => by cases e⟩, fun σ hσ => ?_, fun b hb => ?_⟩ rest
          · rcases List.mem_cons.1 hσ with rfl | hσ
            · exact List.mem_cons_self
            · cases hσ
          · simp only [placeRegions, nowRegions, stmtsRegions, stmtRegions, terminalRegions, laterRegions, List.append_nil, List.mem_singleton] at hb
            subst hb; exact List.mem_cons_self
      | _ => cases hp

theorem give_ok {sites : List Site} (hH : ∀ σ ∈ sites, H σ.region) {around : List (Frame M.Op M.Ask)} {v : Vars M} {short : Bool} {a : Option M.Value}
    (h : AroundOK G role blocks all sites around) (hv : VarsOK G R H v)
    (hs : short = true → a = some M.undefined) (ha : ∀ b, a = some b → ∃ r, Takes G r sites around ∧ R r b) {p : At M} (hp : give short a v around = .goes p) :
    GoesOn G role blocks all R H sites (laterRegions sites around) p := by
  cases sites with
  | nil => cases around with
    | nil => cases hp
    | cons => exact h.elim
  | cons here sites => cases around with
    | nil => exact h.elim
    | cons f around =>
      obtain ⟨⟨later, reads, hl, hr, hf⟩, hrest, hsite⟩ := h
      have hg : ∀ b ∈ here.region :: laterRegions sites around, b ∈ laterRegions (here :: sites) (f :: around) := fun b hb => by
        simp only [laterRegions, List.mem_cons, List.cons_append, List.mem_append] at hb ⊢
        exact hb.imp_right .inr
      have hcons : ∀ b ∈ here.region :: laterRegions (here :: sites) (f :: around), b ∈ laterRegions (here :: sites) (f :: around) := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.mem_cons_self
        · exact hb
      have hsites : ∀ σ ∈ here :: here :: sites, σ ∈ here :: sites := fun σ hσ => by
        rcases List.mem_cons.1 hσ with rfl | hσ
        · exact List.mem_cons_self
        · exact hσ
      have write {x : Option Place} (ht : ∀ r, Takes G r (here :: sites) (f :: around) → lvalueOK G here r x = true) : VarsOK G R H (Tree.write v x a) := by
        cases a with
        | none =>
          cases x with
          | none => exact hv
          | some x => exact hv.set hR (r := []) (fun b hb => by cases hb) (fun b hb => by cases hb) fun b hb => by cases hb
        | some a => obtain ⟨r, hr, hra⟩ := ha a rfl; exact hv.write hR (hH here List.mem_cons_self) (fun b hb => by cases hb; exact hra) (ht r hr)
      cases f with
      | assign x rest =>
        cases hp
        exact ⟨here, sites, ⟨⟨⟨later, reads, hl, hr, hf⟩, hrest, hsite⟩, write fun _ h => h, fun _ _ e => by cases e⟩, fun _ h => h, fun _ h => h⟩
      | before x is u =>
        cases hp
        refine value_ok (by simp only [valueOK, Bool.and_eq_true]; exact ⟨hf.1, hf.2.1⟩) hf.2.2 hrest hsite (write fun _ h => h) (fun _ h => h) hg
      | logical ask right =>
        refine choose_ok hp ⟨here, sites, ⟨⟨fun h => (by cases h), hrest, hsite⟩, hv, fun short b e => ?_⟩, fun _ h => h, hg⟩ (value_ok hf.1 hf.2 hrest hsite hv (fun _ h => h) hg)
        cases e; exact ha b rfl
      | conditional ask yes no =>
        exact choose_ok hp (value_ok hf.1.1 hf.1.2 hrest hsite hv (fun _ h => h) hg) (value_ok hf.2.1 hf.2.2 hrest hsite hv (fun _ h => h) hg)
      | optional ask x rest =>
        have empty {v : Vars M} (hv : VarsOK G R H v) : GoesOn G role blocks all R H (here :: sites) (laterRegions (here :: sites) (Frame.optional ask x rest :: around))
            (.inside (.given true M.undefined) around v) :=
          ⟨here, sites, ⟨⟨fun _ => rfl, hrest, hsite⟩, hv, fun _ _ e => by cases e; exact ⟨[], hf.2.less fun b hb => (by cases hb), hR.undefined _⟩⟩, fun _ h => h, hg⟩
        simp only [give] at hp
        split at hp
        · next hshort => cases hp; rw [hs hshort]; exact empty hv
        · exact choose_ok hp (value_ok hf.1 hf.2 hrest hsite (write fun _ h => h) (fun _ h => h) hg) (empty (write fun _ h => h))
      | init l | update l =>
        cases hp
        exact value_ok (sites := here :: sites) hf.1 trivial ⟨⟨later, reads, hl, hr, hf⟩, hrest, hsite⟩ (hsite.push nofun) hv hsites hcons
      | test l =>
        refine choose_ok hp ⟨here, here :: sites, ⟨⟨⟨laterRegions (here :: sites) (.body l :: around), framesReads (.body l :: around), fun _ h => h, fun _ h => h, ?_⟩,
          ⟨⟨later, reads, hl, hr, hf⟩, hrest, hsite⟩, hsite.push nofun⟩, hv, fun _ _ e => by cases e⟩, hsites, fun b hb => ?_⟩ (rest_ok hrest hsite hv (fun _ h => h) hg)
        · rw [stmtsOK_any _ later _ reads _ hf.2.2.2]; exact hf.2.2.1
        · simp only [placeRegions, nowRegions, laterRegions, frameRegions, List.mem_cons, List.cons_append, List.mem_append] at hb ⊢
          rcases hb with hb | hb | hb | hb | hb
          · exact .inl hb
          · exact .inr (.inl hb)
          · exact .inl hb
          · exact .inr (.inl hb)
          · exact .inr (.inr hb)
      | _ => cases hp

/-! ## Statements -/

omit hR in
/-- The last part of what is around. -/
theorem around_part {around around' : List (Frame M.Op M.Ask)} (h : around' <:+ around) : ∀ {sites : List Site}, AroundOK G role blocks all sites around →
    ∃ sites', sites' <:+ sites ∧ AroundOK G role blocks all sites' around' ∧ ∀ b ∈ laterRegions sites' around', b ∈ laterRegions sites around := by
  obtain ⟨xs, rfl⟩ := h
  induction xs with
  | nil => exact fun h => ⟨_, List.suffix_rfl, h, fun _ h => h⟩
  | cons x xs ih =>
    intro sites h
    cases sites with
    | nil => exact h.elim
    | cons here sites =>
      obtain ⟨sites', h₁, h₂, h₃⟩ := ih h.2.1
      refine ⟨sites', h₁.trans (List.suffix_cons _ _), h₂, fun b hb => ?_⟩
      simp only [List.cons_append, laterRegions, List.mem_cons, List.mem_append]
      exact .inr (.inr (h₃ b hb))

omit hR in
theorem AroundOK.head {sites : List Site} {f : Frame M.Op M.Ask} {around : List (Frame M.Op M.Ask)} (h : AroundOK G role blocks all sites (f :: around)) : ∃ here rest, sites = here :: rest := by
  cases sites with
  | nil => exact h.elim
  | cons here rest => exact ⟨here, rest, rfl⟩

omit hR in
theorem breaks_ok {label : Option Nat} {sites : List Site} {around around' : List (Frame M.Op M.Ask)} {v : Vars M} (h : AroundOK G role blocks all sites around) (hv : VarsOK G R H v)
    (hb : breaks label around = some around') : GoesOn G role blocks all R H sites (laterRegions sites around) (.inside (.stmts []) around' v) := by
  obtain ⟨f, hs⟩ := breaks_part hb
  obtain ⟨sites', h₁, h₂, h₃⟩ := around_part hs h
  obtain ⟨here, rest, rfl⟩ := h₂.head
  refine rest_ok h₂.2.1 h₂.2.2 hv (fun σ hσ => h₁.subset hσ) fun b hb => h₃ b ?_
  simp only [laterRegions, List.mem_cons, List.cons_append, List.mem_append] at hb ⊢
  exact hb.imp_right .inr

omit hR in
theorem continues_ok {label : Option Nat} {sites : List Site} {around around' : List (Frame M.Op M.Ask)} {l : Loop M.Op M.Ask} {v : Vars M}
    (h : AroundOK G role blocks all sites around) (hv : VarsOK G R H v) (hb : continues label around = some (l, around')) :
    GoesOn G role blocks all R H sites (laterRegions sites around) (l.again around' v) := by
  obtain ⟨sites', h₁, h₂, h₃⟩ := around_part (continues_part hb) h
  obtain ⟨here, rest, rfl⟩ := h₂.head
  exact again_ok h₂ hv (fun σ hσ => h₁.subset hσ) h₃

/-- What was thrown can have objects of all regions. -/
theorem catches_ok {sites : List Site} (hH : ∀ σ ∈ sites, H σ.region) {around around' : List (Frame M.Op M.Ask)} {x : Option Place} {handler : List (Stmt M.Op M.Ask)} {v : Vars M} {a : Option M.Value}
    (h : AroundOK G role blocks all sites around) (hv : VarsOK G R H v) (ha : ∀ b, a = some b → R all b) (hb : catches around = some (x, handler, around')) :
    GoesOn G role blocks all R H sites (laterRegions sites around) (.inside (.stmts handler) around' (Tree.write v x a)) := by
  obtain ⟨sites', h₁, h₂, h₃⟩ := around_part (catches_part hb) h
  obtain ⟨here, rest, rfl⟩ := h₂.head
  obtain ⟨⟨later, reads, hl, hr, hf⟩, h₂, hsite⟩ := h₂
  exact ⟨here, rest, ⟨⟨⟨later, reads, hl, hr, hf.1⟩, h₂, hsite⟩, hv.write hR (hH here (h₁.subset List.mem_cons_self)) ha hf.2, fun _ _ e => by cases e⟩, fun σ hσ => h₁.subset hσ, h₃⟩

omit hR in
theorem labeled_ok (label : Option Label) (here : Site) {sites : List Site} {around : List (Frame M.Op M.Ask)} (h : AroundOK G role blocks all sites around) (hsite : SiteIn here sites around) :
    ∃ sites', (AroundOK G role blocks all sites' (labeled label around) ∧ SiteIn here sites' (labeled label around)) ∧ (∀ σ ∈ sites', σ ∈ here :: sites) ∧
      (∀ b ∈ laterRegions sites' (labeled label around), b ∈ here.region :: laterRegions sites around) ∧ framesReads (labeled label around) = framesReads around := by
  unfold labeled
  split
  · refine ⟨here :: sites, ⟨⟨⟨laterRegions sites around, framesReads around, fun _ h => h, fun _ h => h, trivial⟩, h, hsite⟩, hsite.push nofun⟩, fun _ h => h, fun b hb => ?_, rfl⟩
    simpa only [laterRegions, frameRegions, List.append_nil, List.cons_append, List.nil_append] using hb
  · exact ⟨sites, ⟨h, hsite⟩, fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h, rfl⟩

omit hR in
/-- Some statements that come with what is around them. -/
theorem stmts_ok {here : Site} {sites' : List Site} {around' : List (Frame M.Op M.Ask)} {ss : List (Stmt M.Op M.Ask)} {v : Vars M} {later reads regions : List Nat} {old : List Site}
    (h : stmtsOK G role blocks all here later reads ss = true) (ha : AroundOK G role blocks all sites' around') (hsite : SiteIn here sites' around') (hl : ∀ b ∈ laterRegions sites' around', b ∈ later)
    (hr : ∀ x ∈ framesReads around', x ∈ reads) (hv : VarsOK G R H v) (ho : ∀ σ ∈ here :: sites', σ ∈ old)
    (hg : ∀ b ∈ here.region :: stmtsRegions ss ++ laterRegions sites' around', b ∈ regions) : GoesOn G role blocks all R H old regions (.inside (.stmts ss) around' v) :=
  ⟨here, sites', ⟨⟨⟨later, reads, hl, hr, h⟩, ha, hsite⟩, hv, fun _ _ e => by cases e⟩, ho, hg⟩

omit hR in
theorem arms_ok {here : Site} {later reads : List Nat} (cases : List (Case M.Op M.Ask)) (h : casesOK G role blocks all here later reads cases = true) :
    (stmtsOK G role blocks all here later reads (Case.default cases) = true ∧ ∀ b ∈ stmtsRegions (Case.default cases), b ∈ casesRegions cases) ∧
      ∀ a ∈ Case.arms cases, stmtsOK G role blocks all here later reads a.2 = true ∧ ∀ b ∈ stmtsRegions a.2, b ∈ casesRegions cases := by
  have bodies : ∀ cases : List (Case M.Op M.Ask), casesOK G role blocks all here later reads cases = true → stmtsOK G role blocks all here later reads (cases.flatMap Case.body) = true := by
    intro cases
    induction cases with
    | nil => exact fun _ => rfl
    | cons c cases ih =>
      obtain ⟨t, b⟩ := c
      intro h
      simp only [casesOK, Bool.and_eq_true] at h
      refine stmtsOK_append b _ (stmtsOK_later (fun x hx => ?_) (fun x hx => ?_) h.1) (ih h.2)
      · rwa [show stmtsRegions (List.map Case.body cases).flatten = casesRegions cases from cases_regions cases] at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (caseBodies_reads cases _ hx)
        · exact List.mem_append_right _ hx
  have all' (t : Option Place) (b : List (Stmt M.Op M.Ask)) (cases : List (Case M.Op M.Ask)) (h : casesOK G role blocks all here later reads (⟨t, b⟩ :: cases) = true) :
      stmtsOK G role blocks all here later reads (b ++ cases.flatMap Case.body) = true ∧ ∀ x ∈ stmtsRegions (b ++ cases.flatMap Case.body), x ∈ casesRegions (⟨t, b⟩ :: cases) :=
    ⟨bodies (⟨t, b⟩ :: cases) h, fun x hx => by rwa [stmtsRegions_append, cases_regions] at hx⟩
  induction cases with
  | nil => exact ⟨⟨rfl, fun _ h => h⟩, fun a ha => by cases ha⟩
  | cons c cases ih =>
    obtain ⟨t, b⟩ := c
    have h' := h
    simp only [casesOK, Bool.and_eq_true] at h'
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := ih h'.2
    have more {ss : List (Stmt M.Op M.Ask)} (h : stmtsOK G role blocks all here later reads ss = true ∧ ∀ b ∈ stmtsRegions ss, b ∈ casesRegions cases) :
        stmtsOK G role blocks all here later reads ss = true ∧ ∀ x ∈ stmtsRegions ss, x ∈ casesRegions (⟨t, b⟩ :: cases) :=
      ⟨h.1, fun x hx => List.mem_append_right _ (h.2 x hx)⟩
    cases t with
    | none => exact ⟨all' none b cases h, fun a ha => more (h₃ a ha)⟩
    | some x =>
      refine ⟨more ⟨h₁, h₂⟩, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact all' (some x) b cases h
      · exact more (h₃ a ha)

theorem terminal_ok (label : Option Label) {here : Site} {sites : List Site} (hH : ∀ σ ∈ sites, H σ.region) {around : List (Frame M.Op M.Ask)} {v : Vars M} {later reads : List Nat} {t : Terminal M.Op M.Ask}
    (h : AroundOK G role blocks all sites around) (hsite : SiteIn here sites around) (hv : VarsOK G R H v) (ht : terminalOK G role blocks all here later reads t = true)
    (hflat : terminalFlat t = true)
    (hh : here.region ∈ later) (hl : ∀ b ∈ laterRegions sites around, b ∈ later) (hr : ∀ x ∈ framesReads around, x ∈ reads) {p : At M} (hp : t.turn label around v = .goes p) :
    GoesOn G role blocks all R H (here :: sites) (here.region :: terminalRegions t ++ laterRegions sites around) p := by
  have frames {p : At M} (h : GoesOn G role blocks all R H sites (laterRegions sites around) p) :
      GoesOn G role blocks all R H (here :: sites) (here.region :: terminalRegions t ++ laterRegions sites around) p := by
    obtain ⟨h', s', h₁, h₂, h₃⟩ := h
    exact ⟨h', s', h₁, fun σ hσ => List.mem_cons_of_mem _ (h₂ σ hσ), fun b hb => by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inr (h₃ b hb))⟩
  have rest : GoesOn G role blocks all R H (here :: sites) (here.region :: terminalRegions t ++ laterRegions sites around) (.inside (.stmts []) around v) :=
    rest_ok h hsite hv (fun _ h => h) fun b hb => by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢; exact hb.imp_right .inr
  -- a loop begins
  have loop {u : Value M.Op M.Ask} {f : Frame M.Op M.Ask} (hu : valueOK G role here u = true) (ht : Takes G (valueHas G role here u) (here :: sites) (f :: around))
      (hf : FrameOK G role blocks all here (laterRegions sites around) (framesReads around) sites around f) (hg : ∀ b ∈ frameRegions f, b ∈ terminalRegions t) (hns : ∀ s, f ≠ .scope s) :
      GoesOn G role blocks all R H (here :: sites) (here.region :: terminalRegions t ++ laterRegions sites around) (.inside (.value u) (f :: around) v) := by
    refine value_ok (sites := here :: sites) hu ht ⟨⟨_, _, fun _ h => h, fun _ h => h, hf⟩, h, hsite⟩ (hsite.push hns) hv (fun σ hσ => ?_) fun b hb => ?_
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact List.mem_cons_self
      · exact hσ
    · simp only [laterRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with hb | hb | hb | hb
      · exact .inl hb
      · exact .inl hb
      · exact .inr (.inl (hg b hb))
      · exact .inr (.inr hb)
  have any {ss : List (Stmt M.Op M.Ask)} (hs : stmtsOK G role blocks all here [] [] ss = true) (hb : (stmtsBlocks ss).isEmpty = true) (l r : List Nat) :
      stmtsOK G role blocks all here l r ss = true ∧ stmtsBlocks ss = [] := by
    have hb := List.isEmpty_iff.1 hb
    exact ⟨by rw [stmtsOK_any l [] r [] ss hb]; exact hs, hb⟩
  obtain ⟨sites', ⟨hl₁, hls⟩, hl₂, hl₃, hl₄⟩ := labeled_ok (G := G) (role := role) (blocks := blocks) (all := all) label here h hsite
  have body {ss : List (Stmt M.Op M.Ask)} (hs : stmtsOK G role blocks all here later reads ss = true) (hg : ∀ b ∈ stmtsRegions ss, b ∈ terminalRegions t) :
      GoesOn G role blocks all R H (here :: sites) (here.region :: terminalRegions t ++ laterRegions sites around) (.inside (.stmts ss) (labeled label around) v) := by
    refine stmts_ok hs hl₁ hls (fun b hb => ?_) (fun x hx => hr x (hl₄ ▸ hx)) hv (fun σ hσ => ?_) fun b hb => ?_
    · rcases List.mem_cons.1 (hl₃ b hb) with rfl | hb
      · exact hh
      · exact hl b hb
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact List.mem_cons_self
      · exact hl₂ σ hσ
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with hb | hb | hb
      · exact .inl hb
      · exact .inr (.inl (hg b hb))
      · exact (List.mem_cons.1 (hl₃ b hb)).imp_right .inr
  cases t with
  | «break» l how =>
    have left {label : Option Nat} (hp : (match breaks label around with | some around => .goes (.inside (.stmts []) around v) | none => .stops : Turn M (At M)) = .goes p) :
        GoesOn G role blocks all R H sites (laterRegions sites around) p := by
      cases hb : breaks label around with
      | some a => rw [hb] at hp; cases hp; exact breaks_ok h hv hb
      | none => rw [hb] at hp; cases hp
    cases how with
    | implicit => cases hp; exact rest
    | labeled | unlabeled => exact frames (left hp)
  | «continue» l how =>
    have left {label : Option Nat} (hp : (match continues label around with | some (loop, around) => .goes (loop.again around v) | none => .stops : Turn M (At M)) = .goes p) :
        GoesOn G role blocks all R H sites (laterRegions sites around) p := by
      cases hb : continues label around with
      | some a => rw [hb] at hp; cases hp; exact continues_ok h hv hb
      | none => rw [hb] at hp; cases hp
    cases how with
    | implicit => cases hp; exact rest
    | labeled | unlabeled => exact frames (left hp)
  | «return» x =>
    simp only [Terminal.turn] at hp
    split at hp <;> cases hp
  | throw x =>
    simp only [Terminal.turn] at hp
    cases hc : catches around with
    | some a =>
      rw [hc] at hp; cases hp
      exact frames (catches_ok hR hH h hv (fun b hb => hR.more (within_iff.1 ht) (hv _ b hb).1) hc)
    | none => rw [hc] at hp; simp only at hp; split at hp <;> cases hp
  | switch ask x cases =>
    simp only [Terminal.turn] at hp
    split at hp
    · next ss hpick =>
      cases hp
      obtain ⟨a, _, hpick⟩ := Option.bind_eq_some_iff.1 hpick
      obtain ⟨hd, hr'⟩ := arms_ok cases ht
      have hpart : stmtsOK G role blocks all here later reads ss = true ∧ ∀ b ∈ stmtsRegions ss, b ∈ casesRegions cases := by
        rcases pick_mem _ _ _ _ _ _ hpick with rfl | ⟨y, hy⟩
        · exact hd
        · obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
          cases e; exact hr' q hq
      refine stmts_ok (sites' := here :: sites') hpart.1 ⟨⟨_, _, fun _ h => h, fun _ h => h, trivial⟩, hl₁, hls⟩ (hls.push nofun) (fun b hb => ?_)
        (fun x hx => hr x (by simpa only [framesReads, frameReads, List.nil_append, hl₄] using hx)) hv (fun σ hσ => ?_) fun b hb => ?_
      · simp only [laterRegions, frameRegions, List.cons_append, List.nil_append, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hh
        · rcases List.mem_cons.1 (hl₃ b hb) with rfl | hb
          · exact hh
          · exact hl b hb
      · rcases List.mem_cons.1 hσ with rfl | hσ
        · exact List.mem_cons_self
        · rcases List.mem_cons.1 hσ with rfl | hσ
          · exact List.mem_cons_self
          · exact hl₂ σ hσ
      · simp only [laterRegions, frameRegions, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hb ⊢
        rcases hb with hb | hb | hb | hb
        · exact .inl hb
        · exact .inr (.inl (hpart.2 b hb))
        · exact .inl hb
        · exact (List.mem_cons.1 (hl₃ b hb)).imp_right .inr
    · cases hp
  | doWhile b ask t =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    simp only [terminalFlat, Bool.and_eq_true] at hflat
    obtain ⟨hs, hb⟩ := any ht.2 hflat.1 (here.region :: stmtsRegions b ++ laterRegions sites around) (loopReads { label := Label.written label, ask, test := t, body := b } ++ framesReads around)
    refine stmts_ok (sites' := here :: sites) hs ⟨⟨_, _, fun _ h => h, fun _ h => h, ht.1, (fun _ e => by cases e), (any ht.2 hflat.1 _ _).1, hb⟩, h, hsite⟩ (hsite.push nofun)
      (fun _ h => h) (fun _ h => h) hv (fun σ hσ => ?_) fun b hb => ?_
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact List.mem_cons_self
      · exact hσ
    · simp only [laterRegions, frameRegions, terminalRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with hb | hb | hb | hb | hb
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr hb)
  | «while» ask t b =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    simp only [terminalFlat, Bool.and_eq_true] at hflat
    exact loop (f := .test _) ht.1 trivial ⟨ht.1, (fun _ e => by cases e), any ht.2 hflat.1 _ _⟩ (fun _ h => h) nofun
  | «for» i ask t u b =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    simp only [terminalFlat, Bool.and_eq_true] at hflat
    exact loop (f := .init _) ht.1.1.1 trivial ⟨ht.1.1.2, (fun u' e => by cases e; exact ht.1.2), any ht.2 hflat.1 _ _⟩ (fun _ h => h) nofun
  | forOf i ask t b =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    simp only [terminalFlat, Bool.and_eq_true] at hflat
    exact loop (f := .init _) ht.1.1 trivial ⟨ht.1.2, (fun _ e => by cases e), any ht.2 hflat.1 _ _⟩ (fun _ h => h) nofun
  | forIn ask i b =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    simp only [terminalFlat, Bool.and_eq_true] at hflat
    exact loop (f := .test _) ht.1 trivial ⟨ht.1, (fun _ e => by cases e), any ht.2 hflat.1 _ _⟩ (fun _ h => h) nofun
  | «if» ask x yes no =>
    have hno : stmtsOK G role blocks all here later reads (no.getD []) = true := by
      cases no with
      | none => rfl
      | some n => simp only [terminalOK, Bool.and_eq_true] at ht; exact ht.2
    have hyes : stmtsOK G role blocks all here later reads yes = true := by
      cases no <;> simp only [terminalOK, Bool.and_eq_true] at ht <;> exact ht.1
    have hg : terminalRegions (Terminal.if ask x yes no) = stmtsRegions yes ++ stmtsRegions (no.getD []) := by cases no <;> rfl
    exact choose_ok hp (body hyes fun b hb => by rw [hg]; exact List.mem_append_left _ hb) (body hno fun b hb => by rw [hg]; exact List.mem_append_right _ hb)
  | label b => cases hp; exact body ht fun _ h => h
  | «try» b x handler =>
    cases hp
    simp only [terminalOK, Bool.and_eq_true] at ht
    have hl' : ∀ b ∈ laterRegions sites' (labeled label around), b ∈ later := fun b hb => by
      rcases List.mem_cons.1 (hl₃ b hb) with rfl | hb
      · exact hh
      · exact hl b hb
    refine stmts_ok (sites' := here :: sites') ht.1.1 ⟨⟨later, reads, hl', fun y hy => hr y (hl₄ ▸ hy), ht.2, ht.1.2⟩, hl₁, hls⟩ (hls.push nofun) (fun b hb => ?_) (fun y hy => ?_) hv (fun σ hσ => ?_)
      fun b hb => ?_
    · simp only [laterRegions, frameRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      exact hb.imp_right fun h => h.imp_right (hl' b)
    · simp only [framesReads, frameReads, List.mem_append] at hy ⊢
      exact hy.imp_right fun h => hr y (hl₄ ▸ h)
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact List.mem_cons_self
      · rcases List.mem_cons.1 hσ with rfl | hσ
        · exact List.mem_cons_self
        · exact hl₂ σ hσ
    · simp only [laterRegions, frameRegions, terminalRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with hb | hb | hb | hb | hb
      · exact .inl hb
      · exact .inr (.inl (.inl hb))
      · exact .inl hb
      · exact .inr (.inl (.inr hb))
      · exact (List.mem_cons.1 (hl₃ b hb)).imp_right .inr


/-! ## A whole turn -/

/-- Where code begins that was given up, there is a new site. -/
def newSites (here : Site) : Tree.Now M → List Site
  | .stmts (.prunedScope s _ :: _) => if here.block then [] else [{ region := s.id }]
  | _ => []

omit hR in
/-- The instructions after the one that comes next. -/
theorem rest_seen {here : Site} {sites : List Site} {around : List (Frame M.Op M.Ask)} {rest : List (Stmt M.Op M.Ask)} {later reads : List Nat}
    (h : AroundOK G role blocks all sites around) (hsite : SiteIn here sites around) (hl : ∀ b ∈ laterRegions sites around, b ∈ later) (hr : ∀ x ∈ framesReads around, x ∈ reads)
    (hs : stmtsOK G role blocks all here later reads rest = true) : AroundOK G role blocks all (here :: sites) (.stmts rest :: around) ∧
      (∀ b ∈ laterRegions (here :: sites) (Frame.stmts rest :: around), b ∈ here.region :: stmtsRegions rest ++ later) ∧
      ∀ x ∈ framesReads (Frame.stmts rest :: around), x ∈ stmtsReads rest ++ reads :=
  ⟨⟨⟨later, reads, hl, hr, hs⟩, h, hsite⟩, mem_more' hl, mem_more hr⟩

/-- After a turn of the function the check has seen what is left, unless a block begins. -/
theorem turn_ok {here : Site} {sites : List Site} (hH : ∀ σ ∈ here :: sites, H σ.region) {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} (h : PlaceOK G role blocks all R H here sites (.inside now around v))
    (hflat : nowFlat now = true) {p : At M} (hp : turn (.inside now around v) = .goes p) (hb : ∀ s body rest, now ≠ .stmts (.scope s body :: rest))
    (hgot : ∀ {a}, now = .value (.action a) → ∀ x ∈ saysGiven a, ∀ b, v x.decl = some b → R [] b) :
    GoesOn G role blocks all R H (newSites here now ++ here :: sites) (placeRegions here sites (.inside now around v)) p := by
  obtain ⟨⟨hn, ha, hsite⟩, hv, hgiven⟩ := h
  have more {p : At M} (h : GoesOn G role blocks all R H sites (laterRegions sites around) p) :
      GoesOn G role blocks all R H (newSites here now ++ here :: sites) (placeRegions here sites (.inside now around v)) p := by
    obtain ⟨h', s', h₁, h₂, h₃⟩ := h
    refine ⟨h', s', h₁, fun σ hσ => List.mem_append_right _ (List.mem_cons_of_mem _ (h₂ σ hσ)), fun b hb => ?_⟩
    simp only [placeRegions, List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inr (h₃ b hb))
  have twice : ∀ σ ∈ here :: here :: sites, σ ∈ here :: sites := fun σ hσ => by
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact List.mem_cons_self
    · exact hσ
  cases now with
  | given short a =>
    refine more (give_ok hR (fun σ h => hH σ (List.mem_cons_of_mem _ h)) ha hv hn (fun b e => ?_) hp)
    cases e; exact hgiven short b rfl
  | stmts ss =>
    obtain ⟨later, reads, hl, hr, hs⟩ := hn
    cases ss with
    | nil => exact more (done_ok ha hv hp)
    | cons s rest =>
      simp only [stmtsOK, Bool.and_eq_true] at hs
      simp only [nowFlat, stmtsFlat, Bool.and_eq_true] at hflat
      obtain ⟨hr₁, hr₂, hr₃⟩ := rest_seen ha hsite hl hr hs.2
      cases s with
      | instr i =>
        cases hp
        obtain ⟨_, x, u, _⟩ := i
        have hi : valueOK G role here u = true ∧ lvalueOK G here (valueHas G role here u) x = true := by
          have := hs.1; simpa only [stmtOK, instrOK, Bool.and_eq_true] using this
        refine value_ok (sites := here :: sites) hi.1 hi.2 ⟨⟨later, reads, hl, hr, hs.2⟩, ha, hsite⟩ (hsite.push nofun) hv (fun σ hσ => twice σ hσ) fun b hb => ?_
        simp only [placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.nil_append, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
        rcases hb with hb | hb | hb
        · exact .inl hb
        · exact .inl hb
        · exact .inr hb
      | scope s body => exact absurd rfl (hb s body rest)
      | prunedScope s body =>
        cases hp
        have hs' := hs.1
        simp only [stmtOK] at hs'
        split at hs'
        · next hblock =>
          refine stmts_ok (sites' := here :: sites) hs' hr₁ (hsite.push nofun) hr₂ hr₃ hv (fun σ hσ => List.mem_append_right _ (twice σ hσ)) fun b hb => ?_
          simp only [placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
          rcases hb with hb | hb | hb | hb | hb
          · exact .inl hb
          · exact .inr (.inr (.inl (.inl hb)))
          · exact .inl hb
          · exact .inr (.inr (.inl (.inr hb)))
          · exact .inr (.inr (.inr hb))
        · next hblock =>
          simp only [Bool.and_eq_true] at hs'
          have hfree : openBlocks around = [] := hsite.free (by simpa using hblock)
          refine stmts_ok (here := { region := s.id }) (sites' := here :: sites) hs'.2 hr₁ (by
            unfold SiteIn; rw [show openBlocks (Frame.stmts rest :: around) = [] from hfree]) (fun b hb => List.mem_cons_of_mem _ (hr₂ b hb)) hr₃ hv (fun σ hσ => ?_) fun b hb => ?_
          · simp only [newSites]
            rw [ite_eq_right hblock]
            exact hσ
          · simp only [placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
            rcases hb with hb | hb | hb | hb | hb
            · exact .inr (.inl hb)
            · exact .inr (.inr (.inl (.inl hb)))
            · exact .inl hb
            · exact .inr (.inr (.inl (.inr hb)))
            · exact .inr (.inr (.inr hb))
      | terminal t label id loc =>
        obtain ⟨h', s', h₁, h₂, h₃⟩ := terminal_ok hR label hH hr₁ (hsite.push nofun) hv hs.1 hflat.1 (by simp) hr₂ hr₃ hp
        refine ⟨h', s', h₁, fun σ hσ => twice σ (h₂ σ hσ), fun b hb => ?_⟩
        have := h₃ b hb
        simp only [placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.cons_append, List.mem_cons, List.mem_append] at this ⊢
        rcases this with hb | hb | hb | hb | hb
        · exact .inl hb
        · exact .inr (.inl (.inl hb))
        · exact .inl hb
        · exact .inr (.inl (.inr hb))
        · exact .inr (.inr hb)
  | value u =>
    obtain ⟨hu, ht⟩ := hn
    have same {u' : Value M.Op M.Ask} {f : Frame M.Op M.Ask} (hu' : valueOK G role here u' = true) (ht' : Takes G (valueHas G role here u') (here :: sites) (f :: around))
        (hf : FrameOK G role blocks all here (laterRegions sites around) (framesReads around) sites around f) (hg : frameRegions f = []) (hns : ∀ s, f ≠ .scope s) :
        GoesOn G role blocks all R H (here :: sites) (placeRegions here sites (.inside (.value u) around v)) (.inside (.value u') (f :: around) v) := by
      refine value_ok (sites := here :: sites) hu' ht' ⟨⟨_, _, fun _ h => h, fun _ h => h, hf⟩, ha, hsite⟩ (hsite.push hns) hv twice fun b hb => ?_
      simp only [placeRegions, nowRegions, laterRegions, hg, List.nil_append, List.cons_append, List.mem_cons] at hb ⊢
      rcases hb with hb | hb | hb
      · exact .inl hb
      · exact .inl hb
      · exact .inr hb
    cases u with
    | action a =>
      simp only [turn] at hp
      split at hp
      · next x v' hact =>
        cases hp
        have hx : (∀ b, x = some b → R (actionHas G role here a) b) ∧ VarsOK G R H v' := by
          cases a with
          | load y => cases hact; exact ⟨fun b hb => hv.read (fun h => hgot rfl y (by simp [saysGiven, h])) hb, hv⟩
          | store k y z =>
            cases hact
            have hw := writes_home (H := H) (show writesOK G here (actionHas G role here (.store k y z)) y.decl = true from hu) (hH here List.mem_cons_self)
            have hz := fun b hb => hv.read (b := b) (fun h => hgot rfl z (by simp [saysGiven, h])) hb
            refine ⟨hz, hv.set hR (r := hasIn G z) hz ?_ fun _ _ => hw⟩
            simp only [valueOK, actionOK, writesOK, Bool.and_eq_true, within_iff] at hu; exact hu.1
          | declare k y =>
            cases hact
            have hw := writes_home (H := H) (show writesOK G here (actionHas G role here (.declare k y)) y.decl = true from hu) (hH here List.mem_cons_self)
            exact ⟨fun b hb => by cases hb; exact hR.undefined _, hv.set hR (r := []) (fun b hb => by cases hb; exact hR.undefined _) (fun b hb => by cases hb) fun _ _ => hw⟩
          | op => simp only [Action.act] at hact; split at hact <;> cases hact
        exact ⟨here, sites, ⟨⟨fun e => (by cases e), ha, hsite⟩, hx.2, fun _ b e => by cases e; exact ⟨_, ht, hx.1 b rfl⟩⟩, fun _ h => h, fun _ h => h⟩
      · cases hp
      · cases hp
    | logical ask l r =>
      cases hp
      simp only [valueOK, Bool.and_eq_true] at hu
      exact same hu.1 (ht.less fun b hb => List.mem_append_left _ hb) ⟨hu.2, ht.less fun b hb => List.mem_append_right _ hb⟩ rfl nofun
    | conditional ask t yes no =>
      cases hp
      simp only [valueOK, Bool.and_eq_true] at hu
      exact same hu.1 trivial ⟨⟨hu.2.1, ht.less fun b hb => List.mem_append_left _ hb⟩, hu.2.2, ht.less fun b hb => List.mem_append_right _ hb⟩ rfl nofun
    | sequence is u => cases is with
      | nil =>
        cases hp
        simp only [valueOK, instrsOK, Bool.and_eq_true] at hu
        exact ⟨here, sites, ⟨⟨⟨hu.2, ht⟩, ha, hsite⟩, hv, fun _ _ e => by cases e⟩, fun _ h => h, fun _ h => h⟩
      | cons i is =>
        cases hp
        obtain ⟨_, x, w, _⟩ := i
        simp only [valueOK, instrsOK, instrOK, Bool.and_eq_true] at hu
        exact same hu.1.1.1 hu.1.1.2 ⟨hu.1.2, hu.2, ht⟩ rfl nofun
    | optional o ask obj rest =>
      cases hp
      obtain ⟨_, x, w, _⟩ := obj
      simp only [valueOK, instrOK, Bool.and_eq_true] at hu
      exact same hu.1.1 hu.1.2 ⟨hu.2, ht.less fun b hb => List.mem_append_right _ hb⟩ rfl nofun

omit hR in
/-- At the beginning of a block the check has seen all that the block needs. `later` are the regions that are not over then. -/
theorem begin_ok {here : Site} {sites : List Site} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {v : Vars M}
    (h : PlaceOK G role blocks all R H here sites (.inside (.stmts (.scope s body :: rest)) around v)) : here.block = false ∧ ∃ later reads,
      (∀ b ∈ here.region :: stmtsRegions rest ++ laterRegions sites around, b ∈ later) ∧ (s.id ∉ later ∧ ∀ b ∈ stmtsRegions body, b = s.id) ∧
      (∀ x ∈ stmtsReads rest ++ framesReads around, x ∈ reads) ∧ scopeOK G blocks all reads s body = true ∧
      stmtsOK G role blocks all { region := s.id, block := true, open_ := later } [] [] body = true ∧ AroundOK G role blocks all (here :: here :: sites) (.scope s :: .stmts rest :: around) := by
  obtain ⟨⟨⟨later, reads, hl, hr, hs⟩, ha, hsite⟩, hv, _⟩ := h
  simp only [stmtsOK, stmtOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, within_iff, List.mem_singleton] at hs
  exact ⟨hs.1.1.1.1, _, _, mem_more' hl, hs.1.1.1.2, mem_more hr, hs.1.1.2, hs.1.2, ⟨_, _, fun _ h => h, fun _ h => h, hs.1.1.1.1⟩, (rest_seen ha hsite hl hr hs.2).1, hsite.push nofun⟩

/-- The same when its instruction has ended, with a value that the guide allows for it. -/
theorem after_ok {here : Site} {sites : List Site} (hH : ∀ σ ∈ here :: sites, H σ.region) {op : M.Op} {args targets : List Place} {k : Kind} {around : List (Frame M.Op M.Ask)} {v : Vars M}
    (h : PlaceOK G role blocks all R H here sites (.inside (.value (.action (.op op args k targets))) around v)) {e : End M.Value}
    (he : match e with | .value x => R (actionHas G role here (.op op args k targets)) x | .thrown x => R all x) :
    GoesOn G role blocks all R H (here :: sites) (placeRegions here sites (.inside (.value (.action (.op op args k targets))) around v))
      (after (.inside (.value (.action (.op op args k targets))) around v) e) := by
  obtain ⟨⟨⟨hu, ht⟩, ha, hsite⟩, hv, _⟩ := h
  cases e with
  | value x =>
    have hfin : R (actionHas G role here (.op op args k targets)) (v.finish x (targets.map Place.decl)).1 ∧ VarsOK G R H (v.finish x (targets.map Place.decl)).2 := by
      cases targets with
      | nil => exact ⟨he, hv⟩
      | cons y ys =>
        have hw : ∀ z ∈ (y :: ys).map Place.decl, writesOK G here (actionHas G role here (.op op args k (y :: ys))) z = true := fun z hz => by
          simp only [valueOK, actionOK, Bool.and_eq_true, List.all_eq_true] at hu
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
          exact hu.1.1.1 t ht
        have hparts : ∀ u ∈ M.parts x, R (actionHas G role here (.op op args k (y :: ys))) u := fun u hu => hR.parts he hu
        refine ⟨?_, hv.setAll hR (hH here List.mem_cons_self) _ _ (fun u hu => hparts u (List.mem_of_mem_tail hu)) hw⟩
        show R _ ((M.parts x).headD x)
        cases hpx : M.parts x with
        | nil => exact he
        | cons u us => exact hparts u (by rw [hpx]; exact List.mem_cons_self)
    exact ⟨here, sites, ⟨⟨fun e => (by cases e), ha, hsite⟩, hfin.2, fun _ b e => by cases e; exact ⟨_, ht, hfin.1⟩⟩, fun _ h => h, fun _ h => h⟩
  | thrown x =>
    show GoesOn _ _ _ _ _ _ _ _ (match catches around with | some (x', handler, around) => .inside (.stmts handler) around (write v x' x) | none => .ends (.thrown x))
    cases hc : catches around with
    | some q =>
      obtain ⟨h', s', h₁, h₂, h₃⟩ := catches_ok hR (fun σ h => hH σ (List.mem_cons_of_mem _ h)) ha hv (a := some x) (fun b hb => by cases hb; exact he) hc
      exact ⟨h', s', h₁, fun σ hσ => List.mem_cons_of_mem _ (h₂ σ hσ), fun b hb => List.mem_cons_of_mem _ (h₃ b hb)⟩
    | none => exact ⟨here, sites, trivial, fun _ h => h, fun b hb => by cases hb⟩

end

end ReactCompiler.Blocks
