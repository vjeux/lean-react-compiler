import ReactCompiler.Blocks.Laws
import ReactCompiler.Code.Likeness
import ReactCompiler.Flow.Simulation

/-!
# The objects of a JavaScript program

`Setting.memory` says for the machine what `ReactCompiler.Memory` asks of a meaning: where an object is, what is in it, and what comes of something when others take its place. With it
the instructions of JavaScript keep to the laws that the blocks rest on (`footing_lawful`), and garbage makes no difference (`sweeps`).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

/-! ## Which objects are in something -/

section
variable {X : Type} [Holds X]

theorem only_iff {S : Ref → Prop} {x : X} : Only Holds.on S x ↔ ∀ r ∈ Holds.refs x, S r := by
  classical
  refine ⟨fun h r hr => Classical.byContradiction fun hn => ?_, fun h s t hst => Holds.on_congr fun r hr => hst r (h r hr)⟩
  have := Holds.eq_of_on (h (fun t => if S t then t else t + 1) id fun t ht => ite_eq_left ht) r hr
  simp only [hn, if_false, id] at this
  exact absurd this (Nat.succ_ne_self r)

theorem only_occurs (x : X) : Only Holds.on (Occurs Holds.on x) x := by
  rw [only_iff]
  intro r hr h
  exact only_iff.1 h r hr rfl

theorem occurs_on {s : Ref → Ref} {x : X} {r : Ref} (h : Occurs Holds.on x r) : Occurs Holds.on (Holds.on s x) (s r) := fun hn =>
  h (only_iff.2 fun t ht e => only_iff.1 hn (s t) (Holds.mem_on.2 ⟨t, ht, rfl⟩) (by rw [e]))

end

/-! ## The world without its objects -/

/-- Who is running, and what the host keeps. Each execution context has with it what instructions read of it, so that two of them can be the same for an instruction without being one
object. How many steps there were is not a part of it, since no program can find that out. -/
structure Rest (M : Model) (H : HostOps M) where
  context : List (Ref × List (Name × Value M))
  agent : Ref
  host : H.State

/-- What instructions read of an execution context: its function, its realm, and its script or module. -/
def isSaid (f : Name) : Bool := Nat.beq f n%"Function" || Nat.beq f n%"Realm" || Nat.beq f n%"ScriptOrModule"

def saysOf {M : Model} (σ : M.Store) (r : Ref) : List (Name × Value M) := (M.fields σ r).filter fun p => isSaid p.1

def restOf {M : Model} {H : HostOps M} (w : World M H) : Rest M H := ⟨w.context.map fun r => (r, saysOf w.store r), w.agent, w.host⟩

section
variable {M : Model} {H : HostOps M}

/-- The contexts with others in the place of their objects. -/
def onContexts (s : Ref → Ref) (cs : List (Ref × List (Name × Value M))) : List (Ref × List (Name × Value M)) := cs.map fun p => (s p.1, Holds.on s p.2)

instance [Holds H.State] : Holds (Rest M H) where
  on s a := ⟨onContexts s a.context, s a.agent, Holds.on s a.host⟩
  refs a := a.context.flatMap (fun p => p.1 :: Holds.refs p.2) ++ a.agent :: Holds.refs a.host
  on_id a := by
    simp only [onContexts, Holds.on_id, id]
    exact congrArg (fun c => (⟨c, a.agent, a.host⟩ : Rest M H)) (List.map_id' a.context)
  on_on s t a := by simp only [onContexts, Holds.on_on, List.map_map, Function.comp_def]
  on_congr {s t a} h := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at h
    have hc : onContexts s a.context = onContexts t a.context := List.map_congr_left fun p hp => by
      rw [h p.1 (.inl ⟨p, hp, .inl rfl⟩), Holds.on_congr fun r hr => h r (.inl ⟨p, hp, .inr hr⟩)]
    rw [hc, h a.agent (.inr (.inl rfl)), Holds.on_congr fun r hr => h r (.inr (.inr hr))]
  refs_on s a := by simp only [onContexts, List.flatMap_map, List.map_append, List.map_flatMap, List.map_cons, Holds.refs_on]

theorem mem_says {σ : M.Store} {r t : Ref} (h : t ∈ Holds.refs (saysOf σ r)) : ∃ x, cellAt σ r = some x ∧ t ∈ Holds.refs x := by
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 h
  have hp := (List.mem_filter.1 hp).1
  have hk : M.kind σ r ≠ none := fun hk => by
    have := congrArg Contents.fields (M.laws.contents_none σ r hk)
    rw [show M.fields σ r = [] from this] at hp
    cases hp
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  exact ⟨_, by rw [cellAt, hk]; rfl, List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, ht⟩)⟩

end

/-- What is at an address that the store has given out. In a store that a run makes that is always a cell. -/
def placeAt {M : Model} (σ : M.Store) (r : Ref) : Option (Option (Cell M)) := if Nat.blt r (next σ) then some (cellAt σ r) else none

theorem place_has {M : Model} {σ : M.Store} {r : Ref} : placeAt σ r ≠ none ↔ Has σ r := by
  unfold placeAt
  split
  · next h => exact ⟨fun _ => Nat.blt_eq.mp h, fun _ => Option.some_ne_none _⟩
  · next h => exact ⟨fun h => absurd rfl h, fun h' => absurd (Nat.blt_eq.mpr h') h⟩

theorem place_some {M : Model} {σ : M.Store} {r : Ref} (h : Has σ r) : placeAt σ r = some (cellAt σ r) := ite_eq_left (Nat.blt_eq.mpr h)

theorem place_eq {M : Model} {σ : M.Store} {r : Ref} {x : Option (Cell M)} (h : placeAt σ r = some x) : cellAt σ r = x := by
  unfold placeAt at h
  split at h
  · exact Option.some.inj h
  · cases h

instance {X : Type} [Holds X] : Holds (Option X) where
  on s x := x.map (Holds.on s)
  refs x := x.elim [] Holds.refs
  on_id x := by cases x <;> simp [Holds.on_id]
  on_on s t x := by cases x <;> simp [Holds.on_on]
  on_congr {s t x} h := by
    cases x with
    | none => rfl
    | some x => exact congrArg some (Holds.on_congr h)
  refs_on s x := by
    cases x with
    | none => rfl
    | some x => exact Holds.refs_on s x

namespace Setting

variable (S : Setting)

/-- spec 001 FR2: the objects of a JavaScript program. -/
def memory : Memory S.meaning where
  Ref := Ref
  Cell := Option (Cell S.M)
  Rest := Rest S.M S.H
  cell (w : World S.M S.H) := placeAt w.store
  rest (w : World S.M S.H) := restOf w
  world (g : Config S.M S.H) := world g
  onValue s v := onVal (S := S.M.toSorts) s v
  onCell s x := Holds.on (X := Option (Cell S.M)) s x
  onRest s a := Holds.on (X := Rest S.M S.H) s a
  onWaiting s (g : Config S.M S.H) := { g with frames := Holds.on s g.frames }

variable {S}

theorem has_memory {w : World S.M S.H} {r : Ref} : S.memory.Has w r ↔ Has w.store r := place_has

theorem with_iff {T : Ref → Prop} {u w : World S.M S.H} {r : Ref} : with_ S.memory T u w r ↔ AndNew T u.store w.store r :=
  or_congr Iff.rfl (and_congr (not_congr (has_memory (w := u))) (has_memory (w := w)))

theorem with_memory {T : Ref → Prop} {u w : World S.M S.H} : with_ S.memory T u w = AndNew T u.store w.store := funext fun _ => propext with_iff

theorem waiting_only {T : Ref → Prop} {g : Config S.M S.H} : Only S.memory.onWaiting T g ↔ ∀ r ∈ Holds.refs g.frames, T r := by
  rw [← only_iff]
  exact ⟨fun h s t hst => congrArg Config.frames (h s t hst), fun h s t hst => congrArg (fun fs => ({ g with frames := fs } : Config S.M S.H)) (h s t hst)⟩

/-- There is no way out, as the theorem about the steps says it. -/
theorem closed_iff {T : Ref → Prop} {w : World S.M S.H} : S.memory.Closed T w ↔ Shut T w.store ∧ w.Has T := by
  constructor
  · intro h
    have hr := (only_iff (X := Rest S.M S.H)).1 h.rest
    refine ⟨fun {r x} hr hx => ?_, fun r hr' => hr r ?_, hr _ ?_, fun r hr' => hr r ?_⟩
    · exact (only_iff (X := Option (Cell S.M))).1 (h.cells hr (x := some x) (by rw [← hx]; exact place_some (S.cells.below (by rw [hx]; exact Option.some_ne_none _))))
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hr', List.mem_cons_self ..⟩)
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr')
  · rintro ⟨hs, hw⟩
    refine ⟨fun {r x} hr hx => (only_iff (X := Option (Cell S.M))).2 fun t ht => ?_, (only_iff (X := Rest S.M S.H)).2 fun r hr => ?_⟩
    · cases x with
      | none => cases ht
      | some x => exact hs hr (place_eq hx) t ht
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hw.context _ hc
      · obtain ⟨x, hx, hr⟩ := mem_says hr
        exact hs (hw.context c hc) hx r hr
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hw.agent
      · exact hw.host r hr

theorem stays_memory {T : Ref → Prop} {u w : World S.M S.H} (h : Stays T u w) : S.memory.Stays T u w where
  closed := by rw [with_memory]; exact closed_iff.2 ⟨h.store.cells, h.world⟩
  others r hr ht := (place_some (h.store.has r (has_memory.1 hr))).trans ((congrArg some (h.store.others r (has_memory.1 hr) ht)).trans (place_some (has_memory.1 hr)).symm)

/-- Which objects are in a value. -/
theorem value_only {T : Ref → Prop} {v : Value S.M} : Only S.memory.onValue T v ↔ ∀ r ∈ v.refs, T r := only_iff (X := Value S.M)

/-- What a step of an instruction comes to, as a step of the meaning. -/
theorem step_go (g : Config S.M S.H) : S.meaning.step g = go S.P g ∨ S.meaning.step g = .stops := by
  by_cases h : S.GoesOn g
  · exact .inl (step_eq h)
  · exact .inr (step_stops h)

theorem step_gone {T : Ref → Prop} {g : Config S.M S.H} (hf : ∀ r ∈ Holds.refs g.frames, T r) (hc : S.memory.Closed T (world g)) : Gone T g (S.meaning.step g) := by
  rcases step_go g with h | h
  · rw [h]
    obtain ⟨hs, hw⟩ := closed_iff.1 hc
    exact go_inside S.plain S.cells S.answers S.keeps hf hs hw
  · rw [h]; trivial

/-! ## What an instruction looks at -/

/-- Who is running is the same for an instruction, when an object of the first world is where `s` says in the second one. Above a common point the contexts of the two are the same, and at that
point they say the same. -/
def Meets (s : Ref → Ref) (a b : Rest S.M S.H) : Prop :=
  ∃ above below below', a.context = above ++ below ∧ b.context = onContexts s above ++ below' ∧
    (below.head?.map fun p => Holds.on s p.2) = below'.head?.map Prod.snd ∧ b.agent = s a.agent

variable (S) in
/-- All but what an instruction looks at. -/
def worlds : Footing S.memory where
  holds T (g : Config S.M S.H) := ∀ r ∈ Holds.refs g.frames, T r
  sees _ _ := True
  meets := Meets
  going s V (g : Config S.M S.H) (h : Config S.M S.H) := h.frames = Holds.on s g.frames ∧ (∀ r, V r → placeAt h.store (s r) = (placeAt g.store r).map (Holds.on s)) ∧ Meets s (restOf (world g)) (restOf (world h))
  waiting s (g : Config S.M S.H) (h : Config S.M S.H) := h.frames = Holds.on s g.frames

/-- In every world in which these objects are the same, `g` makes the same step. -/
def Same (V : Ref → Prop) (g : Config S.M S.H) : Prop :=
  S.worlds.whole g → ∀ (s : Ref → Ref) (h : Config S.M S.H), S.worlds.going s V g h → Places S.memory s (world g) (world h) → S.worlds.Steps s V g h (S.meaning.step g) (S.meaning.step h)

variable (S) in
/-- spec 002 FR2: what an instruction of JavaScript looks at. Whoever knows the objects of `V` can make its next step when it's the same in every world that is the same there, as far as the
instruction can get to them, and maybe in more. -/
def footing : Footing S.memory := { S.worlds with
  sees := fun V (g : Config S.M S.H) => ∀ T W : Ref → Prop, S.worlds.holds T g → S.memory.Closed T (world g) → (∀ r, V r → T r → W r) → Same W g }

theorem steps_footing {s : Ref → Ref} {V : Ref → Prop} {g h : Config S.M S.H} {x y} (hs : S.worlds.Steps s V g h x y) : S.footing.Steps s V g h x y := by
  cases hs with
  | next he hg => exact .next (F := S.footing) he hg
  | calls he hf hw => exact .calls (F := S.footing) he ⟨hf.cells, hf.rest⟩ hw
  | ends he hf => exact .ends (F := S.footing) he ⟨hf.cells, hf.rest⟩
  | needs => exact .needs
  | stops => exact .stops

/-- spec 002 FR2: the instructions of JavaScript keep to the laws that the blocks rest on. -/
theorem footing_lawful : S.footing.Lawful where
  value_id v := Holds.on_id (X := Value S.M) v
  value_comp s t v := Holds.on_on (X := Value S.M) s t v
  cell_id x := Holds.on_id (X := Option (Cell S.M)) x
  cell_comp s t x := Holds.on_on (X := Option (Cell S.M)) s t x
  rest_id x := Holds.on_id (X := Rest S.M S.H) x
  waiting_id g := congrArg (fun fs => ({ g with frames := fs } : Config S.M S.H)) (Holds.on_id g.frames)
  waiting_comp s t g := congrArg (fun fs => ({ g with frames := fs } : Config S.M S.H)) (Holds.on_on s t g.frames)
  going_self V g := by
    refine ⟨(Holds.on_id g.frames).symm, fun r _ => ?_, (restOf (world g)).context, [], [], (List.append_nil _).symm, ?_, rfl, rfl⟩
    · cases h : placeAt g.store r with
      | none => exact h
      | some x => exact h.trans (congrArg some (Holds.on_id x).symm)
    · rw [List.append_nil]
      refine ((List.map_congr_left fun p _ => ?_).trans (List.map_id' _)).symm
      exact congrArg (Prod.mk p.1) (Holds.on_id p.2)
  value_only v := only_occurs (X := Value S.M) v
  cell_only x := only_occurs (X := Option (Cell S.M)) x
  value_occurs h := occurs_on (X := Value S.M) h
  cell_occurs h := occurs_on (X := Option (Cell S.M)) h
  undefined _ := rfl
  parts s v := parts_on (M := S.M) (s := s) v
  answer {T s vs} a hs hv := answer_on (M := S.M) (s := s) a vs fun r hr t ht => by
    have mem {r : Ref} (hr : r ∈ Holds.refs (X := List (Value S.M)) vs) : T r := by
      obtain ⟨v, hv', hr⟩ := List.mem_flatMap.1 hr
      exact Setting.value_only.1 (hv v hv') r hr
    exact hs r t (mem hr) (mem ht)
  world_start _ _ _ := rfl
  world_back _ _ _ := rfl
  step_has {g w r} h hr := by
    have has := go_has S.plain S.cells S.answers S.keeps g
    have hr := has_memory.1 hr
    rcases step_go g with e | e
    · rw [e] at h
      revert h has
      generalize go S.P g = x
      intro h has
      cases x with
      | next d => cases h; exact has_memory.2 (has r hr)
      | needs => cases h
      | calls => cases h; exact has_memory.2 (has r hr)
      | ends => cases h; exact has_memory.2 (has r hr)
      | stops => cases h
    · rw [e] at h; cases h
  needs_has {g k x g' r} h hx hr := by
    have has := go_has S.plain S.cells S.answers S.keeps g
    rcases step_go g with e | e
    · rw [← e, h] at has; exact has_memory.2 (has x g' hx r (has_memory.1 hr))
    · rw [e] at h; cases h
  holds_more h hg r hr := h r (hg r hr)
  sees_holds {V T g} hs hg hc T' W hg' hc' hW := by
    have both : S.memory.Closed (fun r => T r ∧ T' r) (world g) := by
      obtain ⟨h₁, h₂⟩ := closed_iff.1 hc
      obtain ⟨h₁', h₂'⟩ := closed_iff.1 hc'
      exact closed_iff.2 ⟨fun hr hx t ht => ⟨h₁ hr.1 hx t ht, h₁' hr.2 hx t ht⟩, fun r hr => ⟨h₂.context r hr, h₂'.context r hr⟩, ⟨h₂.agent, h₂'.agent⟩,
        fun r hr => ⟨h₂.host r hr, h₂'.host r hr⟩⟩
    exact hs (fun r => T r ∧ T' r) W (fun r hr => ⟨hg r hr, hg' r hr⟩) both fun r hV hT => hW r ⟨hV, hT.1⟩ hT.2
  start_holds {T vs w} op _ hv r hr := by
    obtain ⟨v, hv', hr⟩ := List.mem_flatMap.1 (plan_refs (M := S.M) op vs r hr)
    exact Setting.value_only.1 (hv v hv') r hr
  next_holds {T g g'} hg hc h := by
    have := step_gone hg hc
    rw [h] at this
    exact ⟨fun r hr => (with_iff (u := world g) (w := world g')).2 (this.1 r hr), stays_memory this.2⟩
  needs_holds {T g k x g'} hg hc h hx := by
    have := step_gone hg hc
    rw [h] at this
    exact ⟨fun r hr => (with_iff (u := world g) (w := world g')).2 ((this x g' hx).1 r hr), stays_memory (this x g' hx).2⟩
  calls_holds {T g f vs w} hg hc h := by
    have := step_gone hg hc
    rw [h] at this
    refine ⟨fun v hv => Setting.value_only.2 fun r hr => ?_, waiting_only.2 fun r hr => .inl (hg r hr), stays_memory this.2⟩
    exact (with_iff (u := world g)).2 (this.1 r (List.mem_flatMap.2 ⟨v, hv, hr⟩))
  ends_holds {T g e w} hg hc h := by
    have := step_gone hg hc
    rw [h] at this
    refine ⟨Setting.value_only.2 fun r hr => ?_, stays_memory this.2⟩
    exact (with_iff (u := world g)).2 (by cases e <;> exact this.1 r hr)
  back_holds {T g e w} hg _ he r hr := by
    rcases comeBack_refs (M := S.M) e g.frames r hr with hr | hr
    · cases e <;> exact Setting.value_only.1 he r hr
    · exact waiting_only.1 hg r hr
  sees_more h hs T W hg hc hW := hs T W hg hc fun r hV hT => hW r (h r hV) hT
  start {s V u w vs} op hf _ _ _ := ⟨start_on (M := S.M) s op vs, hf.cells, hf.rest⟩
  step {s V g h} hg hs hw ha := by
    have all : S.memory.Closed (fun _ => True) (world g) := closed_iff.2 ⟨fun _ _ _ _ => trivial, fun _ _ => trivial, trivial, fun _ _ => trivial⟩
    exact steps_footing (hs (fun _ => True) V (fun _ _ => trivial) all (fun _ h _ => h) hw s h hg ha)
  back {s V u w g h e} hg hf _ _ _ _ := ⟨by
    show comeBack (e.map (onVal s)) h.frames = _
    rw [show h.frames = Holds.on s g.frames from hg]
    exact comeBack_on (M := S.M) e g.frames, hf.cells, hf.rest⟩
  waiting_later {s s' g h T} hg ho hs := Eq.trans hg (Holds.on_congr fun r hr => (hs r (waiting_only.1 ho r hr)).symm)

/-- An instruction begins and goes on in the world that it gets, for the passes that run the same instructions (spec 002 FR1). -/
theorem starts : S.memory.Starts := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-- spec 002 FR2: more garbage makes no difference, and only one value of the first world is like one of the second. -/
theorem sweeps : S.likeness.Sweeps S.memory where
  garbage {m u u' w} h hw hc hr := by
    obtain ⟨c, hc', hm, hh⟩ := h
    obtain ⟨hs, hh'⟩ := closed_iff.1 hw.closed
    have same {r : Ref} (hr : Has u.store r) : placeAt u'.store r = placeAt u.store r := hc r (has_memory.2 hr)
    have has {r : Ref} (hr : Has u.store r) : Has u'.store r := place_has.1 (by rw [same hr]; exact place_has.2 hr)
    obtain ⟨F, hF, hR, hF'⟩ := S.more (σ := u.store) (τ := u'.store)
      (fun r x hx t ht => has_memory.1 (hs (has_memory.2 (S.cells.below (by rw [hx]; exact Option.some_ne_none _))) hx t ht)) (fun _ => has)
      fun r hr => place_eq ((same hr).trans (place_some hr))
    have context : u'.context = u.context := by
      have := congrArg (fun a : Rest S.M S.H => a.context.map Prod.fst) hr
      simpa [restOf, memory, List.map_map, Function.comp_def] using this
    have agent : u'.agent = u.agent := congrArg Rest.agent hr
    have host : u'.host = u.host := congrArg Rest.host hr
    have link : S.Shifted F u u' := by
      refine ⟨?_, ?_, hR, ?_⟩
      · rw [context]
        exact ((List.map_congr_left fun r hr => hF' r (has_memory.1 (hh'.context r hr))).trans (List.map_id' _)).symm
      · rw [agent]; exact (hF' _ (has_memory.1 hh'.agent)).symm
      · rw [host]
        have := S.hostMoved_on u.host hF
        rwa [Holds.on_same fun r hr => hF' r (has_memory.1 (hh'.host r hr))] at this
    refine ⟨m, .refl m, ⟨F, hF, false⟩ :: c, ⟨u, link, hc'⟩, fun r hr => ⟨r, (hF' r (hh r hr)).symm, hm r hr⟩, fun r hr => ?_⟩
    exact has (hh r hr)
  one {m v v' w} h h' := Alike.one (X := Value S.M) (x := v) (y := v') (z := w) h h'

end Setting

end ReactCompiler.Code
