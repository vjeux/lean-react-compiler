import ReactCompiler.Blocks.Hold

/-!
# The objects of a render, by regions

While a render runs, each object that it has made itself and that it can still change is marked with the region that made it (`Marks`). The guide says right which regions one reaches from
where (`HeapOK`, `TopAt`), also while an instruction of the render is running (`WorkAt`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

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
structure HeapOK (G : Guide) (all : List Nat) (κ : Marks mem) (w : M.World) : Prop where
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

theorem given_closed (hF : F.Lawful) {G : Guide} {all : List Nat} {κ : Marks mem} {w : M.World} (h : HeapOK G all κ w) (vs : List M.Value) : mem.Closed (Given κ w vs) w where
  cells {t x} ht hx := by
    rcases ht with ht | ht
    · refine (h.cells hx (by rw [ht]; exact nofun)).mono fun u hu => .inl ?_
      cases hc : κ u with
      | none => rfl
      | some c => obtain ⟨b, hb, _⟩ := hu c hc; rw [ht] at hb; cases hb
    · exact (reach_cells hF ht hx).mono fun _ h => .inr h
  rest := h.rest.mono fun _ h => .inl h

/-- What one reaches from some values is of the regions that the guide says, when these hold no others. -/
theorem reach_allowed {G : Guide} {all : List Nat} {κ : Marks mem} {w : M.World} (h : HeapOK G all κ w) {r : List Nat} (hr : ∀ b ∈ r, ∀ c ∈ G.holds b, c ∈ r)
    (h1 : ∀ b ∈ all, b ∈ G.holds 1) {vs : List M.Value} (hvs : ∀ v ∈ vs, Only mem.onValue (Allowed κ r) v) {t : mem.Ref} (ht : Reach mem w vs t) : Allowed κ r t := by
  by_cases h1r : 1 ∈ r
  · exact fun b hb => hr 1 h1r b (h1 b (h.known hb))
  replace h1 := h1r
  refine ht (Allowed κ r) (fun u x hu hx => (h.cells hx fun e => h1 (hu 1 e)).mono fun u' hu' c hc => ?_) hvs
  obtain ⟨b, hb, hcb⟩ := hu' c hc
  exact hr b (hu b hb) c hcb

/-! ## A render that runs -/

/-- What an instruction is at its place. -/
def roleAt (role : M.Fn → Action M.Op → Role) (f : M.Fn) : At M → Role
  | .inside (.value (.action a)) _ _ => role f a
  | _ => .reads

section
variable (P) (G : M.Fn → Guide) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool)

/-- The block with this number isn't to come any more. -/
def Begun (p : At M) (b : Nat) : Prop := ∀ b' ∈ blocksAt p, b'.1.id ≠ b

abbrev Seen (f : M.Fn) (κ : Marks mem) (w : M.World) (here : Site) (sites : List Site) (p : At M) : Prop :=
  PlaceOK (G f) (role f) (blockIds (P f)) (regionIds (P f)) (Reached mem κ w) (Begun p) here sites p

/-- A render `n` of `f` is at `p`, and none of its instructions is running. -/
structure TopAt (κ : Marks mem) (here : Site) (sites : List Site) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (w : M.World) (x : State (F := Tree.form M) mem) : Prop where
  fn : n.fn = f
  now : n.now = none
  seen : Seen P G role f κ w here sites p
  code : Code P f p
  heap : HeapOK (G f) (regionIds (P f)) κ w
  own : ∀ {t b}, κ t = some b → n.own t
  /-- What it has made and given away is not changed any more. -/
  fixed : ∀ {t}, n.own t → κ t = none → Fixed P x t
  /-- What other renders have made is none of its own. -/
  made : ∀ {h t}, render h → x.2.made h t → κ t = none ∧ mem.Has w t
  mine : ∀ {t}, n.own t → mem.Has w t
  whole : mem.Whole w
  regions : ∀ b ∈ placeRegions here sites p, b ∈ regionIds (P f)
  /-- A block that is still to come has made nothing yet, and no code is in it. -/
  fresh : ∀ b ∈ blocksAt p, (∀ t, κ t ≠ some b.1.id) ∧ ∀ σ ∈ here :: sites, σ.region ≠ b.1.id
  /-- Since its last hook it is the same render. -/
  since : After P n.since x

/-- Nobody changes this object once the next step is done. -/
def Soon (P : Program (Tree.form M)) (y : State (F := Tree.form M) mem) (t : mem.Ref) : Prop := ∀ c, Writes P y.1 c → Fixed P (c, y.2.after P y.1) t

/-- An instruction of a render `n` of `f` is running. It began at `y`, in the world `w₀`, and now the run is at `x`. What is above the function has only what the instruction can get to. -/
structure WorkAt (F : Footing mem) (κ : Marks mem) (here : Site) (sites : List Site) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (op : M.Op) (vs : List M.Value) (w₀ : M.World)
    (y : State (F := Tree.form M) mem) (above below : List (Layer (Tree.form M))) (x : State (F := Tree.form M) mem) : Prop where
  now : n.now = some (p, vs, y)
  start : ∃ b, y.1 = ⟨.function f p w₀, b⟩
  top : TopAt P G role render κ here sites { n with now := none } f p w₀ y
  runs : turn p = .runs op vs
  after : After P y x
  began : ∃ c, Writes P y.1 c ∧ After P (c, y.2.after P y.1) x
  conf : x.1.below = above ++ .function f p :: below
  holds : HoldsNow F (with_ mem (Given κ w₀ vs) w₀ (x.1.world mem)) x.1.now
  layers : ∀ l ∈ above, HoldsLayer mem (with_ mem (Given κ w₀ vs) w₀ (x.1.world mem)) l
  stays : mem.Stays (Given κ w₀ vs) w₀ (x.1.world mem)
  has : ∀ t, mem.Has w₀ t → mem.Has (x.1.world mem) t
  /-- An instruction that calls no hook changes only what the render has made, and not even that if it only looks. -/
  changes : (roleAt role f p).isHook = false → ∀ {t}, mem.Has w₀ t → mem.cell (x.1.world mem) t ≠ mem.cell w₀ t → n.own t ∧
    (roleAt role f p ≠ .calls → roleAt role f p = .stores ∧ ∃ v, vs.head? = some v ∧ Occurs mem.onValue v t)
  made : ∀ {h t}, render h → x.2.made h t → y.2.made h t ∨ (roleAt role f p).isHook = true ∧ ¬mem.Has w₀ t ∧ mem.Has (x.1.world mem) t
  kept : ∀ {t}, mem.Has w₀ t → Fixed P y t → mem.cell (x.1.world mem) t = mem.cell w₀ t
  given : roleAt role f p = .shows ∨ roleAt role f p = .hook → ∀ t, n.own t → Reach mem w₀ vs t → mem.cell (x.1.world mem) t = mem.cell w₀ t ∧ Soon P y t

end

/-! ## Steps -/

theorem PlaceOK.mono {G : Guide} {role : Action M.Op → Role} {blocks all : List Nat} {R R' : List Nat → M.Value → Prop} {H H' : Nat → Prop} (hr : ∀ r v, R r v → R' r v)
    (hh : ∀ b, H b → H' b) {here : Site} {sites : List Site} {p : At M} (h : PlaceOK G role blocks all R H here sites p) : PlaceOK G role blocks all R' H' here sites p := by
  cases p with
  | inside => exact ⟨h.1, fun x a hx => ⟨hr _ _ (h.2.1 x a hx).1, fun b hb => hh b ((h.2.1 x a hx).2 b hb)⟩, fun s a e => (h.2.2 s a e).imp fun r h => ⟨h.1, hr _ _ h.2⟩⟩
  | _ => trivial

/-- Values that stay as they are. -/
theorem PlaceOK.map_same {G : Guide} {role : Action M.Op → Role} {blocks all : List Nat} {R : List Nat → M.Value → Prop} {H : Nat → Prop} {k : M.Value → M.Value}
    (hk : ∀ r v, R r v → k v = v) {here : Site} {sites : List Site} {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M}
    (h : PlaceOK G role blocks all R H here sites (.inside now around v)) :
    (At.inside now around v).map k = .inside now around v := by
  have hv : v.map k = v := funext fun x => by
    show (v x).map k = v x
    cases hx : v x with
    | none => rfl
    | some a => exact congrArg some (hk _ a (h.2.1 x a hx).1)
  have hn : now.map k = now := by
    cases now with
    | given short a => cases a with
      | none => rfl
      | some a => obtain ⟨r, _, hr⟩ := h.2.2 short a rfl; exact congrArg (fun a => Tree.Now.given short (some a)) (hk r a hr)
    | _ => rfl
  show At.inside (now.map k) around (v.map k) = _
  rw [hv, hn]

section
variable {G : M.Fn → Guide} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} (hF : F.Lawful)
include hF

/-- An instruction begins. -/
theorem work_begins {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {w : M.World} {b : List (Layer (Tree.form M))} {o : Past mem}
    (h : TopAt P G role render κ here sites n f p w (⟨.function f p w, b⟩, o)) {op : M.Op} {vs : List M.Value} (hr : turn p = .runs op vs)
    (hg : roleAt role f p = .shows ∨ roleAt role f p = .hook → ∀ t, n.own t → Reach mem w vs t → Soon P (⟨.function f p w, b⟩, o) t) {y' : State (F := Tree.form M) mem}
    (ha : After P (⟨.function f p w, b⟩, o) y') (hy : y' = (⟨.instr (M.start op vs w), .function f p :: b⟩, o)) :
    WorkAt P G role render F κ here sites { n with now := some (p, vs, (⟨.function f p w, b⟩, o)) } f p op vs w (⟨.function f p w, b⟩, o) [] b y' := by
  subst hy
  have hw : mem.world (M.start op vs w) = w := hF.world_start _ _ _
  have hc := given_closed hF h.heap vs
  have hs : Writes P ⟨.function f p w, b⟩ ⟨.instr (M.start op vs w), .function f p :: b⟩ := .inl (step_runs hr)
  have ho : o.after P ⟨.function f p w, b⟩ = o := by simp only [Past.after, show (Tree.form M).turn (P f) p = _ from hr]
  refine ⟨rfl, ⟨b, rfl⟩, ?_, hr, ha, ⟨_, hs, by rw [ho]; exact .here⟩, rfl, ?_, fun _ h => (by cases h), ?_, fun t ht => ?_, fun _ t ht hne => ?_, fun _ h => .inl h, fun _ _ => ?_,
    fun h t ht hv => ⟨?_, hg h t ht hv⟩⟩
  · have e : ({ n with now := none } : Note mem (Tree.form M)) = n := by cases n; cases h.now; rfl
    exact e.symm ▸ h
  · show F.holds (with_ mem _ w (mem.world (M.start op vs w))) _
    rw [hw, with_refl]
    exact hF.start_holds op hc fun v hv => (reach_values hF v hv).mono fun _ h => .inr h
  · show mem.Stays _ w (mem.world (M.start op vs w))
    rw [hw]; exact stays_refl hc
  · show mem.Has (mem.world (M.start op vs w)) t
    rw [hw]; exact ht
  · refine absurd ?_ hne
    show mem.cell (mem.world (M.start op vs w)) t = _
    rw [hw]
  · show mem.cell (mem.world (M.start op vs w)) _ = _
    rw [hw]
  · show mem.cell (mem.world (M.start op vs w)) _ = _
    rw [hw]

omit hF in
/-- One part of a run after another. -/
theorem stays_trans {S : mem.Ref → Prop} {w₀ w w' : M.World} (h₁ : ∀ t, mem.Has w₀ t → mem.Has w t) (h₂ : ∀ t, mem.Has w t → mem.Has w' t) (h : mem.Stays S w₀ w)
    (h' : mem.Stays (with_ mem S w₀ w) w w') : mem.Stays S w₀ w' where
  closed := by have := h'.closed; rwa [with_with h₁ h₂] at this
  others t ht hs := (h'.others t (h₁ t ht) fun hw => hw.elim hs fun hn => hn.1 ht).trans (h.others t ht hs)

omit hF in
theorem writes_has (hF : F.Lawful) {c c' : Conf (Tree.form M)} (h : Writes P c c') {t : mem.Ref} (ht : mem.Has (c.world mem) t) : mem.Has (c'.world mem) t := by
  rcases h with h | ⟨g, k, x, h, hx⟩
  · exact step_has hF h ht
  · obtain ⟨now, b⟩ := c
    cases now with
    | function f p w =>
      cases hp : turn p with
      | goes => rw [step_goes hp] at h; cases h
      | runs => rw [step_runs hp] at h; cases h
      | ends => rw [step_ends hp] at h; unfold goesBack at h; split at h <;> cases h
      | stops => rw [step_stops hp] at h; cases h
    | instr g' =>
      simp only [step] at h
      cases hg : M.step g' with
      | next => rw [hg] at h; cases h
      | calls => rw [hg] at h; cases h
      | ends => rw [hg] at h; simp only at h; unfold goesBack at h; split at h <;> cases h
      | stops => rw [hg] at h; cases h
      | needs k' =>
        rw [hg] at h; cases h
        obtain ⟨g'', hx', rfl⟩ := Option.map_eq_some_iff.1 hx
        exact hF.needs_has hg hx' ht

/-- A function waits for an instruction, and an instruction for a function. -/
def Layered : Bool → List (Layer (Tree.form M)) → Prop
  | _, [] => True
  | true, .instr _ :: b => Layered false b
  | false, .function _ _ :: b => Layered true b
  | _, _ => False

def isFunction : Now (Tree.form M) → Bool
  | .function _ _ _ => true
  | .instr _ => false

/-- What an instruction of a render has done up to the world `w'`. -/
structure Went (P : Program (Tree.form M)) (render : M.Fn → Bool) (role : M.Fn → Action M.Op → Role) (κ : Marks mem) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M)
    (vs : List M.Value) (w₀ : M.World) (y : State (F := Tree.form M) mem) (o : Past mem) (w' : M.World) : Prop where
  stays : mem.Stays (Given κ w₀ vs) w₀ w'
  has : ∀ t, mem.Has w₀ t → mem.Has w' t
  changes : (roleAt role f p).isHook = false → ∀ {t}, mem.Has w₀ t → mem.cell w' t ≠ mem.cell w₀ t → n.own t ∧
    (roleAt role f p ≠ .calls → roleAt role f p = .stores ∧ ∃ v, vs.head? = some v ∧ Occurs mem.onValue v t)
  made : ∀ {h t}, render h → o.made h t → y.2.made h t ∨ (roleAt role f p).isHook = true ∧ ¬mem.Has w₀ t ∧ mem.Has w' t
  kept : ∀ {t}, mem.Has w₀ t → Fixed P y t → mem.cell w' t = mem.cell w₀ t
  given : roleAt role f p = .shows ∨ roleAt role f p = .hook → ∀ t, n.own t → Reach mem w₀ vs t → mem.cell w' t = mem.cell w₀ t ∧ Soon P y t

/-- What has come of it when it has ended with `e`. -/
structure Ended (P : Program (Tree.form M)) (render : M.Fn → Bool) (role : M.Fn → Action M.Op → Role) (κ : Marks mem) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M)
    (vs : List M.Value) (w₀ : M.World) (y : State (F := Tree.form M) mem) (o : Past mem) (e : End M.Value) (w' : M.World) : Prop extends
    Went P render role κ n f p vs w₀ y o w' where
  value : Only mem.onValue (with_ mem (Given κ w₀ vs) w₀ w') e.val

omit hF in
theorem WorkAt.went {G : M.Fn → Guide} {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ : M.World}
    {y : State (F := Tree.form M) mem} {above b : List (Layer (Tree.form M))} {x : State (F := Tree.form M) mem} (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) :
    Went P render role κ n f p vs w₀ y x.2 (x.1.world mem) := ⟨h.stays, h.has, h.changes, h.made, h.kept, h.given⟩

end

end ReactCompiler.Blocks
