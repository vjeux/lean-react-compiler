import ReactCompiler.Blocks.Inner

/-!
# After an instruction of a render

The new objects get the mark of the region, and what was given to React loses it (`marked`). Then the guide is right again (`marked_heap`, `marked_top`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool}

/-! ## The operands -/

/-- A function runs an instruction where its code has one. -/
theorem runs_place {p : At M} {op : M.Op} {vs : List M.Value} (h : turn p = .runs op vs) :
    ∃ args k targets around v, p = .inside (.value (.action (.op op args k targets))) around v ∧ v.read (args.map Place.decl) = some vs := by
  cases p with
  | ends | stops => cases h
  | inside now around v =>
    cases now with
    | given short a => exact absurd h (give_runs around)
    | stmts ss => cases ss with
      | nil => exact absurd h (done_runs around)
      | cons s rest => cases s with
        | instr | scope | prunedScope => cases h
        | terminal t label id loc =>
          exfalso
          cases t <;> simp only [turn, Terminal.turn] at h <;> first
            | (cases h; done)
            | exact choose_runs h
            | (split at h <;> first
                | (cases h; done)
                | (split at h <;> cases h))
    | value u => cases u with
      | action a =>
        simp only [turn] at h
        cases a with
        | load | store | declare => cases h
        | op o args k targets =>
          simp only [Action.act] at h
          cases hr : v.read (args.map Place.decl) with
          | none => rw [hr] at h; cases h
          | some us => rw [hr] at h; cases h; exact ⟨args, k, targets, around, v, rfl, hr⟩
      | sequence is u => cases is <;> cases h
      | _ => cases h

theorem read_mem {v : Vars M} : ∀ {xs : List Nat} {vs : List M.Value}, v.read xs = some vs → ∀ u ∈ vs, ∃ x ∈ xs, v x = some u
  | [], _, h, u, hu => by cases h; cases hu
  | x :: xs, vs, h, u, hu => by
    unfold Vars.read at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨x, List.mem_cons_self, ha⟩
    · obtain ⟨y, hy, h⟩ := read_mem has u hu
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem read_head {v : Vars M} {xs : List Nat} {vs : List M.Value} (h : v.read xs = some vs) {u : M.Value} (hu : vs.head? = some u) : ∃ x, xs.head? = some x ∧ v x = some u := by
  cases xs with
  | nil => cases h; cases hu
  | cons x xs =>
    unfold Vars.read at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, _, rfl⟩ := Option.map_eq_some_iff.1 h
    cases hu; exact ⟨x, rfl, ha⟩

/-! ## The marks -/

/-- The mark of what an instruction has made. -/
def newMark (ρ : Nat) : Role → Option Nat
  | .reads | .computes => some 1
  | .makes | .captures | .finds | .stores | .calls => some ρ
  | _ => none

open Classical in
/-- The marks after an instruction at region `ρ` with the operands `vs`. -/
noncomputable def marked (κ : Marks mem) (ρ : Nat) (r : Role) (vs : List M.Value) (w₀ w' : M.World) : Marks mem := fun t =>
  if mem.New w₀ w' t then newMark ρ r else if frees r = true ∧ Reach mem w₀ vs t then none else κ t

section
variable {κ : Marks mem} {ρ : Nat} {r : Role} {vs : List M.Value} {w₀ w' : M.World} {t : mem.Ref}

theorem marked_new (h : mem.New w₀ w' t) : marked κ ρ r vs w₀ w' t = newMark ρ r := ite_eq_left h
theorem marked_free (h : ¬mem.New w₀ w' t) (hr : frees r = true) (ht : Reach mem w₀ vs t) : marked κ ρ r vs w₀ w' t = none := by
  unfold marked; rw [ite_eq_right h, ite_eq_left ⟨hr, ht⟩]
theorem marked_old (h : ¬mem.New w₀ w' t) (hr : ¬(frees r = true ∧ Reach mem w₀ vs t)) : marked κ ρ r vs w₀ w' t = κ t := by
  unfold marked; rw [ite_eq_right h, ite_eq_right hr]

/-- An object that was there has its mark, or none any more. -/
theorem marked_some (h : ¬mem.New w₀ w' t) {b : Nat} (hb : marked κ ρ r vs w₀ w' t = some b) : κ t = some b ∧ ¬(frees r = true ∧ Reach mem w₀ vs t) := by
  by_cases hr : frees r = true ∧ Reach mem w₀ vs t
  · rw [marked_free h hr.1 hr.2] at hb; cases hb
  · rw [marked_old h hr] at hb; exact ⟨hb, hr⟩

theorem marked_none (h : ¬mem.New w₀ w' t) (hk : κ t = none) : marked κ ρ r vs w₀ w' t = none := by
  by_cases hr : frees r = true ∧ Reach mem w₀ vs t
  · exact marked_free h hr.1 hr.2
  · rw [marked_old h hr]; exact hk

end

/-- What the check has found out of an instruction at region `ρ` whose operands reach the regions `rs`, and the first one of them `rs₁`. -/
structure Fits (G : Guide M.Op M.Ask) (r : Role) (ρ : Nat) (rs rs₁ : List Nat) : Prop where
  closed : ∀ b ∈ rs, ∀ c ∈ G.holds b, c ∈ rs
  closes : r = .closes → rs = []
  makes : r = .makes ∨ r = .captures ∨ r = .finds ∨ r = .stores ∨ r = .calls → ρ ∈ G.holds ρ ∧ ∀ b ∈ rs, b ∈ G.holds ρ
  stores : r = .stores → ∀ b ∈ rs₁, b = ρ ∧ ρ ≠ 0 ∧ ρ ≠ 1
  calls : r = .calls → ∀ b ∈ rs, b = ρ ∧ ρ ≠ 0 ∧ ρ ≠ 1
  lends : r = .lends → ∀ b ∈ rs, b ∈ G.lent

section
variable {G : Guide M.Op M.Ask} {all : List Nat} {κ : Marks mem} {ρ : Nat} {r : Role} {rs rs₁ : List Nat} {vs : List M.Value} {w₀ w' : M.World}

theorem own_mem {here : Site} {b : Nat} (h : b ∈ here.own) : b = here.region ∧ here.region ≠ 0 ∧ here.region ≠ 1 := by
  unfold Site.own at h
  split at h
  · cases h
  · next hr =>
    cases List.mem_singleton.1 h
    have : ¬here.region ≤ 1 := fun h => hr (Nat.ble_eq_true_of_le h)
    exact ⟨rfl, by omega, by omega⟩

/-- What the check has found out of the instruction. -/
theorem fits_of_ok {role : Action M.Op → Role} {here : Site} {op : M.Op} {args targets : List Place} {k : Kind}
    (h : actionOK G role here (.op op args k targets) = true) :
    Fits G (role (.op op args k targets)) here.region (reaches G args) (hasAll G (args.take 1)) := by
  simp only [actionOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hclosed⟩, _⟩, hrole⟩ := h
  simp only [List.all_eq_true, within_iff] at hclosed
  generalize role (.op op args k targets) = r at hrole ⊢
  refine ⟨hclosed, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact List.isEmpty_iff.1 hrole
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · simp only [within_iff] at hrole
      exact ⟨hrole _ List.mem_cons_self, fun b hb => hrole b (List.mem_cons_of_mem _ hb)⟩
    · simp only [within_iff] at hrole
      exact ⟨hrole _ List.mem_cons_self, fun b hb => hrole b (List.mem_cons_of_mem _ hb)⟩
    · simp only [within_iff] at hrole
      exact ⟨hrole _ List.mem_cons_self, fun b hb => hrole b (List.mem_cons_of_mem _ hb)⟩
    · simp only [Bool.and_eq_true, within_iff] at hrole
      exact ⟨hrole.2 _ List.mem_cons_self, fun b hb => hrole.2 b (List.mem_cons_of_mem _ hb)⟩
    · simp only [Bool.and_eq_true, within_iff] at hrole
      have := hrole.2 _ List.mem_cons_self
      exact ⟨this, fun b hb => by rw [(own_mem (hrole.1 b hb)).1]; exact this⟩
  · rintro rfl
    simp only [Bool.and_eq_true, within_iff] at hrole
    exact fun b hb => own_mem (hrole.1 b hb)
  · rintro rfl
    simp only [Bool.and_eq_true, within_iff] at hrole
    exact fun b hb => own_mem (hrole.1 b hb)
  · rintro rfl
    simp only [Bool.and_eq_true, within_iff] at hrole
    exact hrole.2

/-- All that an instruction could get to has a mark that an object of region `ρ` can hold, or none at all. -/
theorem marked_given (hs : Fits G r ρ rs rs₁) (hr : ∀ t, Reach mem w₀ vs t → Allowed κ rs t) {t : mem.Ref} (ht : with_ mem (Given κ w₀ vs) w₀ w' t) {c : Nat}
    (hc : marked κ ρ r vs w₀ w' t = some c) : newMark ρ r = some 1 ∨ newMark ρ r = some ρ ∧ c ∈ G.holds ρ := by
  by_cases hn : mem.New w₀ w' t
  · rw [marked_new hn] at hc
    cases r <;> simp only [newMark] at hc ⊢ <;> first
      | (cases hc; done)
      | exact .inl trivial
      | (cases hc; exact .inr ⟨by trivial, (hs.makes (by simp)).1⟩)
  · obtain ⟨hk, hfree⟩ := marked_some hn hc
    have hreach : Reach mem w₀ vs t := ht.resolve_right hn |>.resolve_left fun h => by rw [hk] at h; cases h
    have hin := hr t hreach c hk
    cases r <;> simp only [newMark] <;> first
      | exact .inl trivial
      | exact .inr ⟨by trivial, (hs.makes (by simp)).2 c hin⟩
      | exact absurd ⟨rfl, hreach⟩ hfree
      | (rw [hs.closes rfl] at hin; cases hin)

theorem marked_heap (hF : F.Lawful) (h : HeapOK G all κ w₀) (hw₀ : mem.Whole w₀) (hst : mem.Stays (Given κ w₀ vs) w₀ w') (hhas : ∀ t, mem.Has w₀ t → mem.Has w' t)
    (hs : Fits G r ρ rs rs₁) (hr : ∀ t, Reach mem w₀ vs t → Allowed κ rs t) (hr₁ : ∀ v, vs.head? = some v → ∀ t, Occurs mem.onValue v t → Allowed κ rs₁ t)
    (hch : r.isHook = false → ∀ {t}, mem.Has w₀ t → mem.cell w' t ≠ mem.cell w₀ t → κ t ≠ none ∧
      (r ≠ .calls → r = .stores ∧ ∃ v, vs.head? = some v ∧ Occurs mem.onValue v t))
    (hrest : r.isHook = false → mem.rest w' = mem.rest w₀) (hρ : ρ ∈ all) (h1 : 1 ∈ all) : HeapOK G all (marked κ ρ r vs w₀ w') w' where
  cells {t x} hx ht1 := by
    refine (hF.cell_only x).mono fun u hu c hc => ?_
    -- an object that holds one that the instruction could get to, and has the mark of the new ones
    have holds (ht : marked κ ρ r vs w₀ w' t = newMark ρ r) (hu : with_ mem (Given κ w₀ vs) w₀ w' u) : ∃ b, marked κ ρ r vs w₀ w' t = some b ∧ c ∈ G.holds b := by
      rcases marked_given hs hr hu hc with he | ⟨he, hin⟩
      · exact absurd (ht.trans he) ht1
      · exact ⟨ρ, ht.trans he, hin⟩
    by_cases hn : mem.New w₀ w' t
    · exact holds (marked_new hn) ((hst.closed.cells (.inr hn) hx).occurs hu)
    · have ht₀ : mem.Has w₀ t := Classical.byContradiction fun h => hn ⟨h, fun e => by rw [hx] at e; cases e⟩
      -- an object that was there and is as it was
      have same (he : mem.cell w' t = mem.cell w₀ t) : ∃ b, marked κ ρ r vs w₀ w' t = some b ∧ c ∈ G.holds b := by
        have hx₀ : mem.cell w₀ t = some x := he ▸ hx
        have hun : ¬mem.New w₀ w' u := fun h => h.1 ((hw₀.cells hx₀).occurs hu)
        obtain ⟨hku, hfree⟩ := marked_some hun hc
        by_cases hk1 : κ t = some 1
        · by_cases hfr : frees r = true ∧ Reach mem w₀ vs t
          · exact absurd ⟨hfr.1, (reach_cells hF hfr.2 hx₀).occurs hu⟩ hfree
          · exact absurd ((marked_old hn hfr).trans hk1) ht1
        · obtain ⟨b, hb, hin⟩ := (h.cells hx₀ hk1).occurs hu c hku
          by_cases hfr : frees r = true ∧ Reach mem w₀ vs t
          · exact absurd ⟨hfr.1, (reach_cells hF hfr.2 hx₀).occurs hu⟩ hfree
          · exact ⟨b, (marked_old hn hfr).trans hb, hin⟩
      by_cases he : mem.cell w' t = mem.cell w₀ t
      · exact same he
      · have hg : Given κ w₀ vs t := Classical.byContradiction fun h => he (hst.others t ht₀ h)
        cases hh : r.isHook with
        | true =>
          -- what a hook can change belongs to React
          have hfr : frees r = true := by cases r <;> first | rfl | cases hh
          have hnew : newMark ρ r = none := by cases r <;> first | rfl | cases hh
          refine holds ?_ ((hst.closed.cells (.inl hg) hx).occurs hu)
          rw [hnew]
          exact hg.elim (marked_none hn) (marked_free hn hfr)
        | false =>
          obtain ⟨hk, hwhy⟩ := hch hh ht₀ he
          have hreach : Reach mem w₀ vs t := hg.resolve_left hk
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
          have hbρ : b = ρ ∧ newMark ρ r = some ρ ∧ frees r = false := by
            by_cases hcalls : r = .calls
            · subst hcalls; exact ⟨(hs.calls rfl b (hr t hreach b hb)).1, rfl, rfl⟩
            · obtain ⟨rfl, v, hv, ho⟩ := hwhy hcalls
              exact ⟨(hs.stores rfl b (hr₁ v hv t ho b hb)).1, rfl, rfl⟩
          refine holds ?_ ((hst.closed.cells (.inl hg) hx).occurs hu)
          rw [marked_old hn (by rw [hbρ.2.2]; exact nofun), hb, hbρ.1, hbρ.2.1]
  rest := by
    cases hh : r.isHook with
    | true =>
      have hnew : newMark ρ r = none := by cases r <;> first | rfl | cases hh
      refine hst.closed.rest.mono fun u hu => ?_
      cases hc : marked κ ρ r vs w₀ w' u with
      | none => rfl
      | some c =>
        rcases marked_given hs hr hu hc with he | ⟨he, _⟩ <;> rw [hnew] at he <;> cases he
    | false =>
      rw [hrest hh]
      have h₂ := hw₀.rest
      refine ((h.rest.both h₂)).mono fun u hu => marked_none (fun hn => hn.1 hu.2) hu.1
  there {t b} hb := by
    by_cases hn : mem.New w₀ w' t
    · exact hn.2
    · exact hhas t (h.there (marked_some hn hb).1)
  known {t b} hb := by
    by_cases hn : mem.New w₀ w' t
    · rw [marked_new hn] at hb
      cases r <;> simp only [newMark] at hb <;> first
        | (cases hb; done)
        | (cases hb; exact h1)
        | (cases hb; exact hρ)
    · exact h.known (marked_some hn hb).1

end

end ReactCompiler.Blocks
