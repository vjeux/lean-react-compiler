import ReactCompiler.Blocks.Since
import ReactCompiler.Blocks.Regions
import ReactCompiler.Flow.Check

/-!
# The facts are so

What `Since` knows at a point is so when a run is there (`KnownIn`). That stays so with each step of the function (`known_turn`) and when one of its instructions has ended (`known_after`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem}

/-- What a fact says of the variables `ws` in the world `w`, where `κ` has the regions of the objects. -/
def Fact.Holds (κ : Marks mem) (w : M.World) (ws : Vars M) : Fact → Prop
  | .given x => ∀ a, ws x = some a → Reached mem κ w [] a
  | .same x y => ws x = ws y
  | .inside x y => ∀ a b, ws x = some a → ws y = some b → Only mem.onValue (mem.Has w) a ∧ Only mem.onValue (fun t => mem.Has w t ∧ Reach mem w [a] t) b

/-- At this place of the chart the facts of `S` are so. -/
def KnownIn (S : Point M.Op M.Ask → List Fact → Prop) (κ : Marks mem) (w : M.World) : Chart.At M (Point M.Op M.Ask) → Prop
  | .inside p ws => ∃ fs, S p fs ∧ ∀ f ∈ fs, f.Holds κ w ws
  | _ => True

section
variable {κ : Marks mem} {w : M.World} {ws : Vars M}

/-- A fact is so for other variables when those that it speaks of have the same values. -/
theorem Fact.Holds.other {f : Fact} (h : f.Holds κ w ws) {ws' : Vars M} (hs : ∀ z, f.speaksOf z = true → ws' z = ws z) : f.Holds κ w ws' := by
  cases f with
  | given x => exact fun a ha => h a (by rw [← hs x (by simp [speaksOf])]; exact ha)
  | same x y => show ws' x = ws' y; rw [hs x (by simp [speaksOf]), hs y (by simp [speaksOf])]; exact h
  | inside x y => exact fun a b ha hb => h a b (by rw [← hs x (by simp [speaksOf])]; exact ha) (by rw [← hs y (by simp [speaksOf])]; exact hb)

theorem move_none {moves : List (Nat × Chart.Source)} {x : Nat} (h : moves.lookup x = none) : Chart.move moves ws x = ws x := by simp only [Chart.move, h]

theorem lookup_mem {moves : List (Nat × Chart.Source)} {x : Nat} {s : Chart.Source} (h : moves.lookup x = some s) : (x, s) ∈ moves := by
  induction moves with
  | nil => cases h
  | cons m moves ih =>
    rw [List.lookup_cons] at h
    split at h
    · next he => cases h; rw [eq_of_beq he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem also_holds {stays : Nat → Bool} {y z : Nat} {f g : Fact} (h : f.Holds κ w ws) {ws' : Vars M} (hs : ∀ x, stays x = true → ws' x = ws x) (hz : ws' z = ws y)
    (hg : g ∈ f.also stays y z) : g.Holds κ w ws' := by
  cases f with
  | given x =>
    simp only [Fact.also] at hg
    split at hg
    · next e => subst e; cases List.mem_singleton.1 hg; exact fun a ha => h a (by rw [← hz]; exact ha)
    · cases hg
  | same u v =>
    have h : ws u = ws v := h
    simp only [Fact.also, List.mem_append] at hg
    rcases hg with hg | hg <;> split at hg <;> first
      | (cases hg; done)
      | (rename_i e; obtain ⟨rfl, he⟩ := e; cases List.mem_singleton.1 hg; show ws' _ = ws' _; rw [hz, hs _ he]; first | exact h | exact h.symm)
  | inside u v =>
    simp only [Fact.also, List.mem_append] at hg
    rcases hg with hg | hg <;> split at hg <;> first
      | (cases hg; done)
      | (rename_i e; obtain ⟨rfl, he⟩ := e; cases List.mem_singleton.1 hg; first
          | exact fun a b ha hb => h a b (by rw [← hz]; exact ha) (by rw [← hs _ he]; exact hb)
          | exact fun a b ha hb => h a b (by rw [← hs _ he]; exact ha) (by rw [← hz]; exact hb))

theorem moved_holds {fs : List Fact} (h : ∀ f ∈ fs, f.Holds κ w ws) (moves : List (Nat × Chart.Source)) : ∀ f ∈ moved moves fs, f.Holds κ w (Chart.move moves ws) := by
  intro f hf
  simp only [moved, List.mem_append, List.mem_filter, List.mem_flatMap] at hf
  have stays : ∀ x, (moves.lookup x).isNone = true → Chart.move moves ws x = ws x := fun x hx => move_none (Option.isNone_iff_eq_none.1 hx)
  rcases hf with ⟨hf, ha⟩ | ⟨⟨z, s⟩, _, hf⟩
  · refine (h f hf).other fun z hz => move_none ?_
    cases hl : moves.lookup z with
    | none => rfl
    | some s =>
      have := List.all_eq_true.1 ha _ (lookup_mem hl)
      rw [hz] at this; cases this
  · cases s with
    | undefined | nothing => cases hf
    | var y =>
      simp only at hf
      split at hf
      · next hz =>
        have hz : Chart.move moves ws z = ws y := by simp only [Chart.move, hz, Chart.Source.get]
        rcases List.mem_append.1 hf with hf | hf
        · split at hf
          · next hy =>
            cases List.mem_singleton.1 hf
            show Chart.move moves ws z = Chart.move moves ws y
            rw [hz, stays y hy]
          · cases hf
        · obtain ⟨g, hg, hf⟩ := List.mem_flatMap.1 hf
          exact also_holds (h g hg) stays hz hf
      · cases hf

theorem Onward.known {S : Point M.Op M.Ask → List Fact → Prop} {p : Point M.Op M.Ask} {fs : List Fact} (h : Onward S p fs) {ws : Vars M} (hf : ∀ f ∈ fs, f.Holds κ w ws) :
    KnownIn S κ w (.inside p ws) := by
  obtain ⟨gs, hg, hS⟩ := h
  exact ⟨gs, hS, fun g h => hf g (hg g h)⟩

/-- A turn of the function that runs no instruction. -/
theorem known_turn {role : Action M.Op → Role} {f : Function M.Op M.Ask} {S : Point M.Op M.Ask → List Fact → Prop} (hS : Follows role f S) {q q' : Chart.At M (Point M.Op M.Ask)}
    (h : KnownIn S κ w q) (ht : f.chart.turn q = .goes q') : KnownIn S κ w q' := by
  cases q with
  | ends | stops => cases ht
  | inside p ws =>
    obtain ⟨fs, hp, hf⟩ := h
    have hn := hS.next hp
    have go {e : Chart.Edge (Point M.Op M.Ask)} (h : Onward S e.to (moved e.moves fs)) : KnownIn S κ w (e.enter ws) := h.known (moved_holds hf e.moves)
    simp only [Chart.turn, show f.chart.act p = p.act from rfl] at ht
    cases ha : p.act <;> rw [ha] at ht hn <;> simp only [NextOK] at hn <;> simp only at ht
    · cases ht
    · split at ht <;> cases ht
    · split at ht <;> cases ht
    · cases ht; exact go hn
    · split at ht
      · cases ht
        split
        · exact go hn.1
        · exact go hn.2
      · cases ht
    · split at ht
      · next e he =>
        cases ht
        obtain ⟨v, _, he⟩ := Option.bind_eq_some_iff.1 he
        have picked : ∀ {arms : List (Nat × Chart.Edge (Point M.Op M.Ask))} {o e : Chart.Edge (Point M.Op M.Ask)} {ask : M.Ask}, ws.pick ask v o arms = some e →
            e = o ∨ ∃ a ∈ arms, a.2 = e := by
          intro arms o e ask
          induction arms with
          | nil => intro h; cases h; exact .inl rfl
          | cons a arms ih =>
            intro h
            obtain ⟨x, e'⟩ := a
            simp only [Vars.pick] at h
            obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · cases h; exact .inr ⟨_, List.mem_cons_self, rfl⟩
            · exact (ih h).imp_right fun ⟨a, ha, he⟩ => ⟨a, List.mem_cons_of_mem _ ha, he⟩
        rcases picked he with rfl | ⟨a, ha, rfl⟩
        · exact go hn.2
        · exact go (hn.1 a ha)
      · cases ht
    · split at ht <;> cases ht

end

/-! ## When objects are replaced -/

section
variable {κ : Marks mem} {w : M.World} {σ : mem.Ref → mem.Ref}

/-- What one gets to is replaced, too. -/
theorem reach_map (hF : F.Lawful) (hcell : ∀ r, mem.cell w (σ r) = (mem.cell w r).map (mem.onCell σ)) {a : M.Value} {t : mem.Ref} (ht : Reach mem w [a] t) :
    Reach mem w [mem.onValue σ a] (σ t) := fun S hS hvs => by
  refine ht (fun r => S (σ r)) (fun r x hr hx => (hF.cell_only x).mono fun u hu => ?_) fun v hv => ?_
  · exact (hS _ _ hr (by rw [hcell, hx]; rfl)).occurs (hF.cell_occurs hu)
  · cases List.mem_singleton.1 hv
    exact (hF.value_only a).mono fun u hu => (hvs _ List.mem_cons_self).occurs (hF.value_occurs hu)

theorem known_map (hF : F.Lawful) (hcell : ∀ r, mem.cell w (σ r) = (mem.cell w r).map (mem.onCell σ)) (hhas : ∀ t, mem.Has w t → mem.Has w (σ t))
    (hnone : ∀ t, mem.Has w t → κ t = none → κ (σ t) = none) {S : Point M.Op M.Ask → List Fact → Prop} {q : Chart.At M (Point M.Op M.Ask)} (h : KnownIn S κ w q) :
    KnownIn S κ w (q.map (mem.onValue σ)) := by
  cases q with
  | ends | stops => trivial
  | inside p ws =>
    obtain ⟨fs, hp, hf⟩ := h
    have get {x : Nat} {a : M.Value} (h : (ws.map (mem.onValue σ)) x = some a) : ∃ b, ws x = some b ∧ a = mem.onValue σ b := by
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, hb, rfl⟩
    refine ⟨fs, hp, fun f h => ?_⟩
    have h := hf f h
    cases f with
    | given x =>
      intro a ha
      obtain ⟨b, hb, rfl⟩ := get ha
      refine hF.value_image (h b hb) fun t ht => ⟨hhas t ht.1, fun c hc => ?_⟩
      rw [hnone t ht.1 (by cases hk : κ t with | none => rfl | some c => cases ht.2 c hk)] at hc; cases hc
    | same x y => exact congrArg (Option.map _) h
    | inside x y =>
      intro a b ha hb
      obtain ⟨a, ha', rfl⟩ := get ha
      obtain ⟨b, hb', rfl⟩ := get hb
      obtain ⟨h₁, h₂⟩ := h a b ha' hb'
      exact ⟨hF.value_image h₁ hhas, hF.value_image h₂ fun t ht => ⟨hhas t ht.1, reach_map hF hcell ht.2⟩⟩

end

/-! ## After an instruction -/

/-- What an instruction with this role has done to the objects when it ends. It began in `w₀` with the operands `vs`. -/
structure Did (mem : Memory M) (r : Role) (κ κ' : Marks mem) (w₀ w' : M.World) (vs : List M.Value) (e : End M.Value) : Prop where
  has : ∀ t, mem.Has w₀ t → mem.Has w' t
  given : ∀ t, mem.Has w₀ t → κ t = none → κ' t = none
  frees : Blocks.frees r = true → ∀ t, mem.Has w₀ t → Reach mem w₀ vs t → κ' t = none
  quiet : isQuiet r = true → ∀ t, mem.Has w₀ t → mem.cell w' t = mem.cell w₀ t
  closes : r = .closes ∨ r = .captures → ∀ v, e = .value v → ∀ b ∈ vs, Only mem.onValue (Reach mem w' [v]) b

section
variable {κ κ' : Marks mem} {w₀ w' : M.World} {ws : Vars M} {r : Role} {vs : List M.Value}

/-- When nothing that was there is changed, one gets to the same as before. -/
theorem reach_later (hw : mem.Whole w₀) {us : List M.Value} (hus : ∀ u ∈ us, Only mem.onValue (mem.Has w₀) u) (h : ∀ t, mem.Has w₀ t → mem.cell w' t = mem.cell w₀ t) {t : mem.Ref}
    (ht : Reach mem w₀ us t) : Reach mem w' us t := fun S hS hvs =>
  (ht (fun u => mem.Has w₀ u ∧ S u) (fun u x hu hx => (hw.cells hx).both (hS u x hu.2 (by rw [h u hu.1]; exact hx))) fun u hu => (hus u hu).both (hvs u hu)).2

/-- What one gets to from something that one gets to. -/
theorem reach_through {w : M.World} {a b : M.Value} (h : Only mem.onValue (Reach mem w [a]) b) {t : mem.Ref} (ht : Reach mem w [b] t) : Reach mem w [a] t := fun S hS hvs =>
  ht S hS fun u hu => by cases List.mem_singleton.1 hu; exact h.mono fun _ hr => hr S hS hvs

theorem Fact.Holds.later (hw : mem.Whole w₀) {e : End M.Value} (hd : Did mem r κ κ' w₀ w' vs e) {f : Fact} (h : f.Holds κ w₀ ws) (hf : ∀ x y, f = .inside x y → isQuiet r = true) :
    f.Holds κ' w' ws := by
  cases f with
  | given x => exact fun a ha => (h a ha).mono fun t ht => ⟨hd.has t ht.1, fun b hb => by
      rw [hd.given t ht.1 (by cases hk : κ t with | none => rfl | some c => cases ht.2 c hk)] at hb; cases hb⟩
  | same => exact h
  | inside x y =>
    intro a b ha hb
    obtain ⟨h₁, h₂⟩ := h a b ha hb
    refine ⟨h₁.mono hd.has, h₂.mono fun t ht => ⟨hd.has t ht.1, reach_later hw (fun u hu => ?_) (hd.quiet (hf x y rfl)) ht.2⟩⟩
    cases List.mem_singleton.1 hu; exact h₁

theorem kept_holds (hw : mem.Whole w₀) {e : End M.Value} (hd : Did mem r κ κ' w₀ w' vs e) {fs : List Fact} (h : ∀ f ∈ fs, f.Holds κ w₀ ws) {written : List Nat} {ws' : Vars M}
    (hs : ∀ z, z ∉ written → ws' z = ws z) : ∀ f ∈ kept r written fs, f.Holds κ' w' ws' := by
  intro f hf
  simp only [kept, List.mem_filter, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨hf, hz, hq⟩ := hf
  refine ((h f hf).later hw hd fun x y e => by subst e; exact hq).other fun z hz' => hs z fun hm => ?_
  rw [hz z hm] at hz'; cases hz'

/-- What an instruction gets to, and what goes along with it. -/
theorem from_reached (hF : F.Lawful) {fs : List Fact} (h : ∀ f ∈ fs, f.Holds κ w₀ ws) {args : List Nat} (hread : ws.read args = some vs) (hvs : ∀ u ∈ vs, Only mem.onValue (mem.Has w₀) u)
    {z : Nat} (hz : z ∈ args ++ args.flatMap fun a => fs.flatMap (·.from_ a)) {c : M.Value} (hc : ws z = some c) :
    ∃ b ∈ vs, Only mem.onValue (fun t => mem.Has w₀ t ∧ Reach mem w₀ [b] t) c := by
  have read : ∀ {xs : List Nat} {us : List M.Value}, ws.read xs = some us → ∀ a ∈ xs, ∃ b ∈ us, ws a = some b := by
    intro xs
    induction xs with
    | nil => intro _ _ a ha; cases ha
    | cons x xs ih =>
      intro us h a ha
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨us', hus, rfl⟩ := Option.map_eq_some_iff.1 h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨u, List.mem_cons_self, hu⟩
      · obtain ⟨b, hb, hab⟩ := ih hus a ha; exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩
  have self {b : M.Value} (hb : b ∈ vs) : Only mem.onValue (fun t => mem.Has w₀ t ∧ Reach mem w₀ [b] t) b := (hvs b hb).both (reach_values hF b List.mem_cons_self)
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨b, hb, hab⟩ := read hread z hz
    rw [hc] at hab; cases hab
    exact ⟨c, hb, self hb⟩
  · obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨f, hf, hm⟩ := List.mem_flatMap.1 hz
    obtain ⟨b, hb, hab⟩ := read hread a ha
    have hf := h f hf
    clear hz
    cases f with
    | given => cases hm
    | same u v =>
      have hf : ws u = ws v := hf
      simp only [Fact.from_, List.mem_append] at hm
      rcases hm with hm | hm <;> split at hm <;> first
        | (cases hm; done)
        | (rename_i e; subst e; cases List.mem_singleton.1 hm)
      · rw [hab, hc] at hf; cases hf; exact ⟨_, hb, self hb⟩
      · rw [hab, hc] at hf; cases hf; exact ⟨_, hb, self hb⟩
    | inside u v =>
      simp only [Fact.from_] at hm
      split at hm
      · rename_i e; subst e; cases List.mem_singleton.1 hm
        exact ⟨b, hb, (hf b c hab hc).2⟩
      · cases hm

/-- The instruction has ended with a value. -/
theorem ran_holds (hF : F.Lawful) (hw : mem.Whole w₀) {v : M.Value} (hd : Did mem r κ κ' w₀ w' vs (.value v)) (hv : Only mem.onValue (mem.Has w') v) {fs : List Fact}
    (h : ∀ f ∈ fs, f.Holds κ w₀ ws) {args : List Nat} (hread : ws.read args = some vs) (hvs : ∀ u ∈ vs, Only mem.onValue (mem.Has w₀) u) (x : Nat) (xs : List Nat) :
    ∀ f ∈ ran r args x xs fs, f.Holds κ' w' ((ws.finish v xs).2.set x (ws.finish v xs).1) := by
  have other : ∀ z, z ∉ x :: xs → ((ws.finish v xs).2.set x (ws.finish v xs).1) z = ws z := fun z hz => by
    simp only [List.mem_cons, not_or] at hz
    simp only [Vars.set, hz.1, ite_false, Check.finish_other hz.2]
  intro f hf
  simp only [ran, List.mem_append] at hf
  have reached {z : Nat} (hz : z ∈ (args ++ args.flatMap fun a => fs.flatMap (·.from_ a)).filter fun z => !(x :: xs).contains z) {c : M.Value}
      (hc : ((ws.finish v xs).2.set x (ws.finish v xs).1) z = some c) : ∃ b ∈ vs, Only mem.onValue (fun t => mem.Has w₀ t ∧ Reach mem w₀ [b] t) c := by
    obtain ⟨hz, hn⟩ := List.mem_filter.1 hz
    rw [other z (by simpa using hn)] at hc
    exact from_reached hF h hread hvs hz hc
  rcases hf with (hf | hf) | hf
  · exact kept_holds hw hd h other f hf
  · split at hf
    · next hr =>
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hf
      intro c hc
      obtain ⟨b, hb, ho⟩ := reached hz hc
      refine ho.mono fun t ht => ⟨hd.has t ht.1, fun c hc => ?_⟩
      have : Reach mem w₀ vs t := fun S hS hvs => ht.2 S hS fun u hu => by cases List.mem_singleton.1 hu; exact hvs b hb
      rw [hd.frees hr t ht.1 this] at hc; cases hc
    · cases hf
  · split at hf
    · next hr =>
      obtain ⟨hr, rfl⟩ := hr
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hf
      intro a c ha hc
      simp only [Vars.set, ite_true, Vars.finish, Option.some.injEq] at ha
      subst ha
      obtain ⟨b, hb, ho⟩ := reached hz hc
      refine ⟨hv, ho.mono fun t ht => ⟨hd.has t ht.1, reach_through (hd.closes hr _ rfl b hb) (reach_later hw (fun u hu => ?_) (hd.quiet (by rcases hr with hr | hr <;> rw [hr] <;> rfl)) ht.2)⟩⟩
      cases List.mem_singleton.1 hu; exact hvs b hb
    · cases hf

/-- An instruction of the function has ended. -/
theorem known_after {role : Action M.Op → Role} {f : Function M.Op M.Ask} {S : Point M.Op M.Ask → List Fact → Prop} (hS : Follows role f S) (hF : F.Lawful) (hw : mem.Whole w₀)
    {p : Point M.Op M.Ask} (h : KnownIn S κ w₀ (.inside p ws)) {op : M.Op} (ht : f.chart.turn (.inside p ws) = .runs op vs) (hvs : ∀ u ∈ vs, Only mem.onValue (mem.Has w₀) u) {e : End M.Value}
    (hev : Only mem.onValue (mem.Has w') e.val) (hd : Did mem (p.role role) κ κ' w₀ w' vs e) : KnownIn S κ' w' (f.chart.after (.inside p ws) e) := by
  obtain ⟨fs, hp, hf⟩ := h
  have hn := hS.next hp
  simp only [Chart.turn, Chart.after, show f.chart.act p = p.act from rfl] at ht ⊢
  cases ha : p.act <;> rw [ha] at ht hn <;> simp only [NextOK] at hn <;> simp only at ht ⊢
  case runs op' args x xs next caught =>
    cases hr : ws.read args with
    | none => rw [hr] at ht; cases ht
    | some us =>
      rw [hr] at ht; cases ht
      cases e with
      | value v => exact hn.1.known (ran_holds hF hw hd hev hf hr hvs x xs)
      | thrown v =>
        cases hc : caught with
        | none => trivial
        | some c =>
          obtain ⟨y, e⟩ := c
          refine (hn.2 y e hc).known (moved_holds (kept_holds hw hd hf fun z hz => ?_) e.moves)
          cases y with
          | none => rfl
          | some y => simp only [Chart.bind, Vars.set, Option.toList, List.mem_singleton] at hz ⊢; rw [ite_eq_right hz]
  all_goals first
    | (cases ht; done)
    | (split at ht <;> cases ht)

end

end ReactCompiler.Blocks
