import Ecma.Machine.Step
import ReactCompiler.Code.Objects

/-!
# Nothing leads out

An algorithm can only get to what it has, to what is in there, and to what it makes. So when nothing leads out of some objects, and only these are in what is running, then after a step only these
and new ones are, and all others are as they were. `Inside` says that of a machine.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine

section
variable {M : Model}

/-! ## What is in a store -/

theorem mem_cell_field {σ : M.Store} {r t : Ref} {f : Name} (h : t ∈ (M.field σ r f).refs) : ∃ x, cellAt σ r = some x ∧ t ∈ Holds.refs x := by
  rw [M.laws.fields_eq] at h
  have hk : M.kind σ r ≠ none := fun hk => by
    have := congrArg Contents.fields (M.laws.contents_none σ r hk)
    rw [show M.fields σ r = [] from this] at h
    cases h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  refine ⟨_, by rw [cellAt, hk]; rfl, List.mem_append_left _ ?_⟩
  have mem : ∀ {fs : List (Name × Value M)}, t ∈ ((find? f fs).getD .absent).refs → t ∈ Holds.refs fs := by
    intro fs
    induction fs with
    | nil => intro h; cases h
    | cons p fs ih =>
      intro h
      rw [find?] at h
      split at h
      · exact List.mem_flatMap.2 ⟨p, List.mem_cons_self .., h⟩
      · obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 (ih h)
        exact List.mem_flatMap.2 ⟨q, List.mem_cons_of_mem _ hq, h⟩
  exact mem h

theorem mem_cell_elems {σ : M.Store} {r t : Ref} (h : t ∈ Holds.refs (M.elems σ r)) : ∃ x, cellAt σ r = some x ∧ t ∈ Holds.refs x := by
  have hk : M.kind σ r ≠ none := fun hk => by
    have := congrArg Contents.elems (M.laws.contents_none σ r hk)
    rw [show M.elems σ r = [] from this] at h
    cases h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  exact ⟨_, by rw [cellAt, hk]; rfl, List.mem_append_right _ (List.mem_append_left _ h)⟩

theorem mem_local {L : Array (Value M)} {i : Nat} {t : Ref} (h : t ∈ (local? L i).refs) : t ∈ Holds.refs L.toList := by
  have : ∀ (vs : List (Value M)) (i : Nat), t ∈ (nth .absent vs i).refs → t ∈ Holds.refs vs := by
    intro vs
    induction vs with
    | nil => intro i h; cases h
    | cons v vs ih =>
      intro i h
      cases i with
      | zero => exact List.mem_append_left _ h
      | succ i => exact List.mem_append_right _ (ih i h)
  exact this _ _ h

/-! ## What the operations of a store change -/

/-- spec 001 FR2: each operation of the store changes the cell that it is about, and that one only. Where there is none, none comes. -/
structure CellLaws (M : Model) : Prop where
  alloc_new : ∀ (σ : M.Store) k fs, cellAt σ (M.alloc σ k fs).1 = none
  alloc : ∀ (σ : M.Store) k fs r, cellAt (M.alloc σ k fs).2 r =
    if r = (M.alloc σ k fs).1 then some { kind := k, fields := present fs, elems := [], props := [], bindings := [], suspended := [] } else cellAt σ r
  setField : ∀ (σ : M.Store) r f v r', cellAt (M.setField σ r f v) r' = if r' = r then (cellAt σ r').map fun c => { c with fields := setIn f v c.fields } else cellAt σ r'
  setElems : ∀ (σ : M.Store) r vs r', cellAt (M.setElems σ r vs) r' = if r' = r then (cellAt σ r').map fun c => { c with elems := vs } else cellAt σ r'
  extend : ∀ (σ : M.Store) r other vs r', cellAt (M.extend σ r other vs) r' = if r' = r then (cellAt σ r').map fun c => { c with elems := M.elems σ other ++ vs } else cellAt σ r'
  setElem : ∀ (σ : M.Store) r i v r', cellAt (M.setElem σ r i v) r' = if r' = r then (cellAt σ r').map fun c => { c with elems := c.elems.set i v } else cellAt σ r'
  push : ∀ (σ : M.Store) r v r', cellAt (M.push σ r v) r' = if r' = r then (cellAt σ r').map fun c => { c with elems := c.elems ++ [v] } else cellAt σ r'
  removeFirst : ∀ (σ : M.Store) r r', cellAt (M.removeFirst σ r) r' = if r' = r then (cellAt σ r').map fun c => { c with elems := c.elems.tail } else cellAt σ r'
  /-- A property has its key and its value, or is one that was there. -/
  setProp : ∀ (σ : M.Store) r k p r', ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.props ∨ q.2 = p ∧ (q.1 = k ∨ ∃ p', (q.1, p') ∈ c.props)) ∧
      cellAt (M.setProp σ r k p) r' = if r' = r then (cellAt σ r').map fun c => { c with props := f c } else cellAt σ r'
  removeProp : ∀ (σ : M.Store) r k r', ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.props) ∧ cellAt (M.removeProp σ r k) r' = if r' = r then (cellAt σ r').map fun c => { c with props := f c } else cellAt σ r'
  setBinding : ∀ (σ : M.Store) r n b r', ∃ f : Cell M → List (M.Str × Binding M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.bindings ∨ q.2 = b) ∧ cellAt (M.setBinding σ r n b) r' = if r' = r then (cellAt σ r').map fun c => { c with bindings := f c } else cellAt σ r'
  removeBinding : ∀ (σ : M.Store) r n r', ∃ f : Cell M → List (M.Str × Binding M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.bindings) ∧ cellAt (M.removeBinding σ r n) r' = if r' = r then (cellAt σ r').map fun c => { c with bindings := f c } else cellAt σ r'
  setSuspended : ∀ (σ : M.Store) r fs r', cellAt (M.setSuspended σ r fs) r' = if r' = r then (cellAt σ r').map fun c => { c with suspended := fs } else cellAt σ r'

/-! ## What somebody touches who has only some objects -/

variable (T : Ref → Prop)

/-- These objects, and those that are new in the second store. -/
def AndNew (σ τ : M.Store) : Ref → Prop := fun r => T r ∨ ¬Has σ r ∧ Has τ r

/-- From the store `σ` to the store `τ` somebody went who had only these objects, and nothing leads out of these and the new ones now. -/
structure Touches (σ τ : M.Store) : Prop where
  /-- No object goes away. -/
  has : ∀ r, Has σ r → Has τ r
  others : ∀ r, Has σ r → ¬T r → cellAt τ r = cellAt σ r
  cells : ∀ {r x}, AndNew T σ τ r → cellAt τ r = some x → ∀ t ∈ Holds.refs x, AndNew T σ τ t

variable {T}

theorem andNew_self (σ : M.Store) : AndNew T σ σ = T := funext fun _ => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩

theorem andNew_trans {σ τ υ : M.Store} (h : ∀ r, Has σ r → Has τ r) (h' : ∀ r, Has τ r → Has υ r) : AndNew (AndNew T σ τ) τ υ = AndNew T σ υ := funext fun r => propext (by
  by_cases hr : Has τ r
  · exact ⟨fun hh => hh.elim (·.imp_right fun q => ⟨q.1, h' r q.2⟩) fun q => absurd hr q.1, fun hh => .inl (hh.imp_right fun q => ⟨q.1, hr⟩)⟩
  · exact ⟨fun hh => hh.elim (·.imp_right fun q => absurd q.2 hr) fun q => .inr ⟨fun hs => hr (h r hs), q.2⟩, fun hh => hh.elim (.inl <| .inl ·) fun q => .inr ⟨hr, q.2⟩⟩)

/-- Nothing leads out of these. -/
def Shut (T : Ref → Prop) (σ : M.Store) : Prop := ∀ {r x}, T r → cellAt σ r = some x → ∀ t ∈ Holds.refs x, T t

theorem Touches.refl {σ : M.Store} (h : Shut T σ) : Touches T σ σ := ⟨fun _ h => h, fun _ _ _ => rfl, by rw [andNew_self]; exact h⟩

theorem Touches.shut {σ τ : M.Store} (h : Touches T σ τ) : Shut (AndNew T σ τ) τ := h.cells

theorem Touches.trans {σ τ υ : M.Store} (h : Touches T σ τ) (h' : Touches (AndNew T σ τ) τ υ) : Touches T σ υ where
  has r hr := h'.has r (h.has r hr)
  others r hr ht := (h'.others r (h.has r hr) fun hn => hn.elim ht fun hn => hn.1 hr).trans (h.others r hr ht)
  cells := by rw [← andNew_trans h.has h'.has]; exact h'.cells

/-- One cell of these is another one now, which has only these in it. -/
theorem Touches.change {σ τ : M.Store} {r : Ref} {f : Cell M → Cell M} (hs : Shut T σ) (hr : T r) (hf : ∀ c, (∀ t ∈ Holds.refs c, T t) → ∀ t ∈ Holds.refs (f c), T t)
    (h : ∀ r', cellAt τ r' = if r' = r then (cellAt σ r').map f else cellAt σ r') : Touches T σ τ := by
  have has : ∀ r', Has τ r' ↔ Has σ r' := fun r' => by
    rw [has_iff, has_iff, h r']
    split
    · cases cellAt σ r' <;> simp
    · exact Iff.rfl
  have new : AndNew T σ τ = T := funext fun r' => propext ⟨fun h => h.elim id fun h => absurd ((has r').1 h.2) h.1, .inl⟩
  refine ⟨fun r' => (has r').2, fun r' _ ht => ?_, ?_⟩
  · rw [h r', ite_eq_right fun e : r' = r => ht (e ▸ hr)]
  · rw [new]
    intro r' x hr' hx
    rw [h r'] at hx
    split at hx
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hf c (hs hr' hc)
    · exact hs hr' hx

/-- A new cell. -/
theorem Touches.alloc (hM : CellLaws M) {σ : M.Store} {k : Name} {fs : List (Name × Value M)} (hs : Shut T σ) (hf : ∀ t ∈ Holds.refs (present fs), T t) :
    Touches T σ (M.alloc σ k fs).2 := by
  have hn : ¬Has σ (M.alloc σ k fs).1 := fun h => has_iff.1 h (hM.alloc_new σ k fs)
  have other : ∀ r, Has σ r → cellAt (M.alloc σ k fs).2 r = cellAt σ r := fun r hr => by
    rw [hM.alloc]
    split
    · next e => rw [e] at hr; exact absurd hr hn
    · rfl
  have has : ∀ r, Has σ r → Has (M.alloc σ k fs).2 r := fun r hr => by rw [has_iff, other r hr]; exact has_iff.1 hr
  refine ⟨has, fun r hr _ => other r hr, fun {r x} hr hx t ht => ?_⟩
  rw [hM.alloc] at hx
  split at hx
  · cases hx
    exact .inl (hf t (by simpa [Holds.refs] using ht))
  · rename_i hne
    rcases hr with hr | ⟨_, hr⟩
    · exact .inl (hs hr hx t ht)
    · rename_i hh
      exact absurd (has_iff.2 (by rw [hx]; exact Option.some_ne_none _)) hh

theorem has_alloc (hM : CellLaws M) (σ : M.Store) (k : Name) (fs : List (Name × Value M)) :
    ¬Has σ (M.alloc σ k fs).1 ∧ Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 :=
  ⟨fun h => has_iff.1 h (hM.alloc_new σ k fs), by rw [has_iff, hM.alloc, ite_eq_left rfl]; exact Option.some_ne_none _⟩

theorem Touches.setElems (hM : CellLaws M) {σ : M.Store} {r : Ref} {vs : List (Value M)} (hs : Shut T σ) (hr : T r) (hv : ∀ t ∈ Holds.refs vs, T t) : Touches T σ (M.setElems σ r vs) :=
  .change hs hr (fun c hc t ht => by
    simp only [Holds.refs, List.mem_append] at hc ht
    rcases ht with ht | ht | ht
    · exact hc t (.inl ht)
    · exact hv t ht
    · exact hc t (.inr (.inr ht))) (hM.setElems σ r vs)

end

/-! ## The machine -/

/-- All there is in the machine beside the activations that are running. -/
structure World (M : Model) (H : HostOps M) where
  context : List Ref
  agent : Ref
  store : M.Store
  host : H.State
  steps : Nat

section
variable {M : Model} {H : HostOps M}

/-- The world that is there while these activations run. -/
def world (c : Config M H) : World M H := ⟨c.context, c.agent, c.store, c.host, c.steps⟩

/-- These activations in a world. -/
def World.running (w : World M H) (frames : List (Frame M.toSorts)) : Config M H := ⟨frames, w.context, w.agent, w.store, w.host, w.steps⟩

variable [Holds H.State] (T : Ref → Prop)

/-- There are no other objects beside the store. -/
structure World.Has (w : World M H) : Prop where
  context : ∀ r ∈ w.context, T r
  agent : T w.agent
  host : ∀ r ∈ Holds.refs w.host, T r

/-- From the world `u` to the world `w` somebody went who had only these objects. -/
structure Stays (u w : World M H) : Prop where
  store : Touches T u.store w.store
  world : w.Has (AndNew T u.store w.store)

/-- What a step comes to when only these objects were there. -/
def Came (c : Config M H) : StepResult M H → Prop
  | .next d => (∀ r ∈ Holds.refs d.frames, AndNew T c.store d.store r) ∧ Stays T (world c) (world d)
  | .needs _ k => ∀ x d, k x = some d → (∀ r ∈ Holds.refs d.frames, AndNew T c.store d.store r) ∧ Stays T (world c) (world d)
  | .done v d => (∀ r ∈ v.refs, AndNew T c.store d.store r) ∧ Stays T (world c) (world d)
  | .stop _ _ => True

variable (H) in
/-- No step of the machine gets to an object that it can't get to. -/
def Inside (P : Machine.Program) : Prop :=
  ∀ (T : Ref → Prop) (c : Config M H), (∀ r ∈ Holds.refs c.frames, T r) → Shut T c.store → (world c).Has T → Came T c (Machine.step P H c)

variable {T}

theorem Stays.of_store {u w : World M H} (hu : u.Has T) (h : Touches T u.store w.store) (hc : w.context = u.context) (ha : w.agent = u.agent) (hh : w.host = u.host) : Stays T u w :=
  ⟨h, fun r hr => .inl (hu.context r (hc ▸ hr)), .inl (ha ▸ hu.agent), fun r hr => .inl (hu.host r (hh ▸ hr))⟩

end

end ReactCompiler.Code
