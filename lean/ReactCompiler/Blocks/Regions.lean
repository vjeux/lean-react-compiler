import ReactCompiler.Blocks.Hold

/-!
# The regions of the objects

While a render runs, each object that it has made itself and that it can still change is marked with the region that made it (`Marks`). The guide says right which regions one reaches from
where (`HeapOK`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem}

/-- The region of an object. Without one it was there before the render, came from a hook or was given to React: nobody changes it any more, or it's none of ours. -/
abbrev Marks (mem : Memory M) := mem.Ref → Option Nat

def Allowed (κ : Marks mem) (r : List Nat) (t : mem.Ref) : Prop := ∀ b, κ t = some b → b ∈ r

/-- From this value one reaches only these regions, and it has only objects that are there. -/
def Reached (mem : Memory M) (κ : Marks mem) (w : M.World) (r : List Nat) (v : M.Value) : Prop := Only mem.onValue (fun t => mem.Has w t ∧ Allowed κ r t) v

theorem reached_allows (hF : F.Lawful) (κ : Marks mem) (w : M.World) : Allows (M := M) (Reached mem κ w) where
  more h hv := hv.mono fun _ ht => ⟨ht.1, fun b hb => h b (ht.2 b hb)⟩
  undefined _ := hF.undefined_only _
  parts h hu := hF.parts_only h _ hu

/-- What the guide says of the regions is right in this world. -/
structure HeapOK (G : Guide M.Op M.Ask) (all : List Nat) (κ : Marks mem) (w : M.World) : Prop where
  /-- Of region 1 nothing is known. -/
  cells : ∀ {t x}, mem.cell w t = some x → κ t ≠ some 1 → Only mem.onCell (fun u => ∀ c, κ u = some c → ∃ b, κ t = some b ∧ c ∈ G.holds b) x
  rest : Only mem.onRest (fun u => κ u = none) (mem.rest w)
  there : ∀ {t b}, κ t = some b → mem.Has w t
  known : ∀ {t b}, κ t = some b → b ∈ all

/-- What an instruction can get to: what belongs to no region, and what one reaches from its operands. -/
def Given (κ : Marks mem) (w : M.World) (vs : List M.Value) (t : mem.Ref) : Prop := κ t = none ∨ Reach mem w vs t

theorem reach_cells (hF : F.Lawful) {w : M.World} {vs : List M.Value} {t : mem.Ref} {x : mem.Cell} (h : Reach mem w vs t) (hx : mem.cell w t = some x) :
    Only mem.onCell (Reach mem w vs) x := (hF.cell_only x).mono fun _ hr S hS hvs => (hS _ _ (h S hS hvs) hx).occurs hr

theorem reach_values (hF : F.Lawful) {w : M.World} {vs : List M.Value} : ∀ v ∈ vs, Only mem.onValue (Reach mem w vs) v := fun v hv =>
  (hF.value_only v).mono fun _ hr _ _ hvs => (hvs v hv).occurs hr

theorem given_closed (hF : F.Lawful) {G : Guide M.Op M.Ask} {all : List Nat} {κ : Marks mem} {w : M.World} (h : HeapOK G all κ w) (vs : List M.Value) : mem.Closed (Given κ w vs) w where
  cells {t x} ht hx := by
    rcases ht with ht | ht
    · refine (h.cells hx (by rw [ht]; exact nofun)).mono fun u hu => .inl ?_
      cases hc : κ u with
      | none => rfl
      | some c => obtain ⟨b, hb, _⟩ := hu c hc; rw [ht] at hb; cases hb
    · exact (reach_cells hF ht hx).mono fun _ h => .inr h
  rest := h.rest.mono fun _ h => .inl h

/-- What one reaches from some values is of the regions that the guide says, when these hold no others. -/
theorem reach_allowed {G : Guide M.Op M.Ask} {all : List Nat} {κ : Marks mem} {w : M.World} (h : HeapOK G all κ w) {r : List Nat} (hr : ∀ b ∈ r, ∀ c ∈ G.holds b, c ∈ r)
    (h1 : ∀ b ∈ all, b ∈ G.holds 1) {vs : List M.Value} (hvs : ∀ v ∈ vs, Only mem.onValue (Allowed κ r) v) {t : mem.Ref} (ht : Reach mem w vs t) : Allowed κ r t := by
  by_cases h1r : 1 ∈ r
  · exact fun b hb => hr 1 h1r b (h1 b (h.known hb))
  replace h1 := h1r
  refine ht (Allowed κ r) (fun u x hu hx => (h.cells hx fun e => h1 (hu 1 e)).mono fun u' hu' c hc => ?_) hvs
  obtain ⟨b, hb, hcb⟩ := hu' c hc
  exact hr b (hu b hb) c hcb

end ReactCompiler.Blocks
