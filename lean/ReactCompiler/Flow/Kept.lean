import ReactCompiler.Flow.Versions

/-!
# What the rules of React ask of a pass

When the check has gone through two functions, and was told what their instructions are for the rules of React, the one goes along with the other in the same world, and instructions that go
together are the same thing for React (`Agrees.keeps`). For that, what is known of an instruction has to be so at once (`Known.Quick`).
-/

namespace ReactCompiler

open Rules (Role AtOnce)

variable {M : Meaning} {N : Known M} {mem : Memory M}

/-- What is known of an instruction is so at once, and it looks at nothing for that. -/
structure Known.Quick (N : Known M) (A : Footing mem) : Prop where
  gives : ∀ {op cs c vs}, N.gives op cs = some c → Fits N.value cs vs → AtOnce op vs (N.value c)
  blind : ∀ {op cs c vs}, N.gives op cs = some c → Fits N.value cs vs → ∀ w, A.sees (fun _ => False) (M.start op vs w)
  idle : ∀ {op}, N.idle op = true → ∀ vs, (∃ v, AtOnce op vs v) ∨ ∀ w, M.step (M.start op vs w) = .stops
  /-- The other instruction begins as this one would. -/
  turns : ∀ {op cs op' keep vs}, N.turns op cs = some (op', keep) → Fits N.value cs vs → ∀ w, M.start op vs w = M.start op' (picks keep vs) w

theorem mem_picks {α : Type} {keep : List Nat} {xs : List α} {x : α} (h : x ∈ picks keep xs) : x ∈ xs := by
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? h

theorem head_picks {α : Type} {keep : List Nat} {xs : List α} (h : keep.head? = some 0) : (picks keep xs).head? = xs.head? := by
  cases keep with
  | nil => cases h
  | cons k keep =>
    cases h
    cases xs with
    | nil =>
      have : picks (0 :: keep) ([] : List α) = [] := List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
      rw [this]
    | cons x xs => rfl

/-- What the check has seen is what the rules ask for. -/
theorem Check.Enough.rules {hm : mem.Starts} (hN : N.Lawful (.equal hm)) {A : Footing mem} (hA : N.Quick A) {P Q : Type} {r : P → Role} {r' : Q → Role} :
    Enough (.equal M) N r r' (Rules.pairing A (Chart.At.role r) (Chart.At.role r')) where
  gives hh hg hf := ⟨hh, _, hA.gives hg hf⟩
  idle hh hi hn hs := ⟨hh, (hA.idle hi _).resolve_right fun h => by
    cases hn with
    | here => rw [h] at hs; cases hs
    | next h' => rw [h] at h'; cases h'⟩
  computes hr hg hf := ⟨hr, hA.blind hg hf, _, hA.gives hg hf, fun s t _ => by rw [hN.fixed, hN.fixed]⟩
  same hr hp := by rw [← hp.eq]; exact ⟨hr, fun _ => rfl, fun _ h => h, rfl, fun _ => rfl⟩
  turns hr hh ht hk hf hp := by
    rw [← hp.eq]
    exact ⟨hr, hA.turns ht hf, fun _ h => mem_picks h, head_picks hk, fun h => absurd (hh.symm.trans h) Bool.false_ne_true⟩

/-- Roles that are the same for the functions and for their charts. -/
theorem Chart.Draws.shown {A : Footing mem} {P Q : Type} {c : Chart M.Op M.Ask P} {d : Chart M.Op M.Ask Q} {F G : Form M} {a : F.Body} {b : G.Body} {ha : c.Draws a} {hb : d.Draws b}
    {r : P → Role} {r' : Q → Role} {role : F.Place → Role} {role' : G.Place → Role} (hr : ha.Roles r role) (hr' : hb.Roles r' role') :
    ha.Shown hb (Rules.pairing A (Chart.At.role r) (Chart.At.role r')) (Rules.pairing A role role') where
  left hp h := ⟨by rw [hr hp]; exact h.1, h.2⟩
  right hq h := ⟨by rw [hr' hq]; exact h.1, h.2⟩
  both hp hq h := ⟨by rw [hr hp, hr' hq]; exact h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [hr hp]; exact h.2.2.2.2⟩

/-- spec 002 FR2: what the check says is enough for the rules of React: in the same world both functions go along with each other, and their instructions are the same for React. -/
theorem Agrees.keeps {F G : Form M} {role : F.Place → Role} {role' : G.Place → Role} {a : F.Body} {b : G.Body} (h : Agrees N role role' a b) {hm : mem.Starts}
    (hN : N.Lawful (.equal hm)) {A : Footing mem} (hA : N.Quick A) : Nonempty (Simulates (.equal hm) (Rules.pairing A role role') a b) := by
  cases h with
  | checked ha hb hr hr' plan h => exact ⟨ha.simulates hb (Chart.Draws.shown hr hr') (Plan.simulates (Likeness.equal_lawful M) hN (.rules hN hA) h)⟩
  | itself ha hb hr hr' =>
    exact ⟨ha.simulates hb (Chart.Draws.shown hr hr') (Chart.itself (Likeness.equal_lawful M) _ fun hp => by rw [← hp.eq]; exact ⟨rfl, fun _ => rfl, fun _ h => h, rfl, fun _ => rfl⟩)⟩

end ReactCompiler
