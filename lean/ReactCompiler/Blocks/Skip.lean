import ReactCompiler.Blocks.Lift

/-!
# A block can be skipped

Where a function that remembers goes on after a block without running it, the source runs the block once more, and it goes like the run that the entry in the cache is from (`again`).
What it makes is the same as what that one made, which nobody has changed. So it can be replaced by that, and then both runs are at the same place again (`beside_skip`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {g₀ : M.Going}

/-! ## Variables -/

theorem read_eq {xs : List Nat} {v w : Vars M} {vs : List M.Value} (h : v.read xs = some vs) (h' : w.read xs = some vs) : ∀ x ∈ xs, v x = w x := by
  induction xs generalizing vs with
  | nil => exact fun _ h => by cases h
  | cons x xs ih =>
    unfold Vars.read at h h'
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨bs, hbs, e⟩ := Option.map_eq_some_iff.1 h'
    cases e
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [ha, hb]
    · exact ih has hbs y hy

theorem dependencies_eq {s : Scope M.Ask} {v w : Vars M} {vs : List M.Value} (h : dependencies s v = some vs) (h' : dependencies s w = some vs) : ∀ x ∈ dependsOn s, v x = w x := by
  unfold dependencies at h h'
  split at h
  · exact read_eq h (by rwa [show s.dependencies.all (·.path.isEmpty) = true from by assumption] at h')
  · cases h

theorem setEach_other {y : Nat} : ∀ (xs : List Nat) (vs : List (Option M.Value)) (v : Vars M), y ∉ xs → v.setEach xs vs y = v y
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, a :: vs, v, h => by
    simp only [List.mem_cons, not_or] at h
    unfold Vars.setEach
    rw [setEach_other xs vs _ h.2]
    exact ite_eq_right h.1

theorem setEach_same {y : Nat} {w : Vars M} : ∀ (xs : List Nat) (v : Vars M), y ∈ xs → v.setEach xs (xs.map w) y = w y
  | x :: xs, v, h => by
    unfold Vars.setEach
    simp only [List.map_cons]
    by_cases hy : y ∈ xs
    · exact setEach_same xs _ hy
    · rw [setEach_other xs _ _ hy]
      rcases List.mem_cons.1 h with rfl | h
      · exact ite_eq_left rfl
      · exact absurd h hy

theorem outputs_read {Ask : Type} {s : Scope Ask} {y : Nat} (h : y ∈ outputs s) : y ∈ scopeReads s := by
  unfold scopeReads
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem depends_read {s : Scope M.Ask} {y : Nat} (h : y ∈ dependsOn s) : y ∈ scopeReads s := by
  unfold scopeReads
  exact List.mem_append_left _ (List.mem_append_left _ h)

/-! ## The same block -/

theorem eq_of_id {bs : List (Scope M.Ask × List (Stmt M.Op M.Ask))} (h : (bs.map (·.1.id)).Nodup) {a b : Scope M.Ask × List (Stmt M.Op M.Ask)} (ha : a ∈ bs) (hb : b ∈ bs)
    (e : a.1.id = b.1.id) : a = b := by
  induction bs with
  | nil => cases ha
  | cons c bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd e.symm (h.1 b hb')
    · exact absurd e (h.1 a ha')
    · exact ih h.2 ha' hb'

theorem pairwise_two {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => cases ha
  | @cons c l hc _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · exact .inl (hc b hb')
    · exact .inr (hc a ha')
    · exact ih ha' hb'

/-! ## The block runs once more -/

/-- What one more run of a block comes to, when it's run in another world. `s` says where its new objects are. -/
structure Rerun (P : Program (Tree.form M)) (mem : Memory M) (r : Ran M) (v : Vars M) (u : M.World) (v' : Vars M) (u' : M.World) (s : mem.Ref → mem.Ref) : Prop where
  steps : ∃ n, Steps P n (bodyStart r.f r.body v u) (bodyEnd r.f v' u')
  old : ∀ t, mem.Has r.world t → s t = t
  new : ∀ t, r.New mem t → mem.New u u' (s t)
  all : ∀ t, mem.New u u' t → ∃ a, r.New mem a ∧ s a = t
  apart : Apart s (mem.Has r.world')
  /-- What was there is as it was, and what is new has the same in it. -/
  still : ∀ t, mem.Has u t → mem.cell u' t = mem.cell u t
  cells : ∀ t, r.New mem t → mem.cell u' (s t) = (mem.cell r.world' t).map (mem.onCell s)
  vars : VarsRel (Moved mem s r.world') (scopeReads r.scope) r.vars' v'
  whole : mem.Whole r.world'

theorem rerun (hF : F.Lawful) {x : Track mem} {r : Ran M} (hr : RunOK P F x r) (hflat : stmtsFlat r.body = true) (hnil : stmtsBlocks r.body = []) {v : Vars M}
    (hv : ∀ y ∈ blockReads r.scope r.body, r.vars y = v y)
    (hm : F.meets id (mem.rest r.world) (mem.rest x.world))
    (later : ∀ {n v' u'}, Steps P n (bodyStart r.f r.body v x.world) (bodyEnd r.f v' u') → ∀ t, Steady P x t → mem.cell u' t = mem.cell x.world t) :
    ∃ v' u' s, Rerun P mem r v x.world v' u' s := by
  obtain ⟨n, hn⟩ := hr.runs
  let V := Known P x r.world
  have hV : ∀ t, V t → mem.Has r.world t := fun t ht => ht.1
  have hfits : F.Fits id V r.world x.world := ⟨fun t ht => by
    rw [show mem.onCell id = id from funext hF.cell_id, Option.map_id]; exact ht.2.1, hm⟩
  have hvars : VarsRel (Moved mem id r.world) (blockReads r.scope r.body) r.vars v := fun y hy => by
    rw [← hv y hy]
    cases h : r.vars y with
    | none => exact .none
    | some a => exact .some ⟨(hF.value_id a).symm, hr.only y hy a h⟩
  have hapart : Places mem id r.world x.world := ⟨fun _ _ _ _ h => h, fun t ht => hr.has t (steps_has hF hn (r := t) ht)⟩
  -- once as a function of its own, to see that it comes to its end
  obtain ⟨d, s₁, hd, _, hmoved⟩ := again hF (P := P) (s := id) (V := V) (c := bodyStart r.f r.body r.vars r.world) (d := bodyStart r.f r.body v x.world)
    (.function (.stmts (hvars.mono fun y hy => by
      simp only [framesReads, List.append_nil] at hy; exact List.mem_append_left _ hy)) hfits hr.whole hapart .nil) hV hn fun k c₁ g _ hk hg => hr.sees hk hg
  obtain ⟨v', u', rfl⟩ : ∃ v' u', d = bodyEnd r.f v' u' := by
    cases hmoved with
    | function h _ _ _ hb =>
      cases hb
      obtain ⟨w, rfl, _⟩ := AtRel.code h
      exact ⟨w, _, rfl⟩
  -- and once with the end of the block around it, to see what it gives
  have hplug (v : Vars M) (w : M.World) : Plugged [.scope r.scope] [] r.f (bodyStart r.f r.body v w) ⟨.function r.f (.inside (.stmts r.body) [.scope r.scope] v) w, []⟩ :=
    .self (around := []) (.body hflat hnil v)
  have hplugged {n : Nat} {v : Vars M} {w : M.World} {v' : Vars M} {w' : M.World} (h : Steps P n (bodyStart r.f r.body v w) (bodyEnd r.f v' w')) :
      Steps P n ⟨.function r.f (.inside (.stmts r.body) [.scope r.scope] v) w, []⟩ ⟨.function r.f (.inside (.stmts []) [.scope r.scope] v') w', []⟩ := by
    obtain ⟨d', hd', hp⟩ := steps_plugged h (alive_end _ _ _) (hplug v w)
    cases hp with
    | self => exact hd'
    | above h => cases h
  obtain ⟨e, s, he, hext, hmoved⟩ := again hF (P := P) (s := id) (V := V) (c := ⟨.function r.f (.inside (.stmts r.body) [.scope r.scope] r.vars) r.world, []⟩)
    (d := ⟨.function r.f (.inside (.stmts r.body) [.scope r.scope] v) x.world, []⟩)
    (.function (.stmts (hvars.mono fun y hy => by
      simpa only [framesReads, frameReads, List.append_nil, blockReads] using hy)) hfits hr.whole hapart .nil) hV (hplugged hn) fun k c₁ g hk hc hg => by
        obtain ⟨c, h₁, h₂⟩ := steps_split (Nat.le_of_lt hk) hn
        obtain ⟨c₂, h₃, hp⟩ := steps_plugged h₁ (alive_steps h₂ (alive_end _ _ _)) (hplug _ _)
        obtain rfl := steps_one hc h₃
        have hw : c₁.world mem = c.world mem := hp.world
        rw [hw]
        refine hr.sees h₁ ?_
        cases hp with
        | self => cases hg
        | above => exact hg
  obtain rfl := steps_one he (hplugged hd)
  cases hmoved with
  | function h hf hu hs hb =>
    obtain ⟨w, hw, hvars'⟩ := AtRel.code h
    cases hw
    have hknown (t : mem.Ref) (ht : V t) : mem.cell u' t = mem.cell x.world t := later hd t ht.2.2
    refine ⟨v', u', s, ⟨n, hd⟩, hext.same, hext.new, hext.all, hs.apart, fun t ht => ?_, fun t ht => hf.cells t (.inr ht), ?_, hu⟩
    · by_cases hk : V t
      · exact hknown t hk
      · exact hext.still t ht fun a ha e => hk (by cases e; exact ha)
    · simpa only [stmtsReads, framesReads, frameReads, List.append_nil, List.nil_append] using hvars'

/-! ## What it has made is replaced -/

open Classical in
/-- What the earlier run has made, for what this one has made. -/
noncomputable def back (s : mem.Ref → mem.Ref) (N : mem.Ref → Prop) (t : mem.Ref) : mem.Ref := if h : ∃ a, N a ∧ s a = t then Classical.choose h else t

section
variable {x : Track mem} {r : Ran M} {v v' : Vars M} {u' : M.World} {s : mem.Ref → mem.Ref} (hr : RunOK P F x r) (h : Rerun P mem r v x.world v' u' s)
include hr h

omit hr in
theorem back_new {a : mem.Ref} (ha : r.New mem a) : back s (r.New mem) (s a) = a := by
  have : ∃ b, r.New mem b ∧ s b = s a := ⟨a, ha, rfl⟩
  unfold back
  rw [dite_eq_left this]
  have hs := Classical.choose_spec this
  exact h.apart _ _ hs.1.2 ha.2 hs.2

omit hr in
theorem back_other {t : mem.Ref} (ht : ¬mem.New x.world u' t) : back s (r.New mem) t = t := by
  unfold back
  rw [dite_eq_right]
  rintro ⟨a, ha, rfl⟩
  exact ht (h.new a ha)

omit hr in
theorem back_old {t : mem.Ref} (ht : mem.Has x.world t) : back s (r.New mem) t = t := back_other h fun hn => hn.1 ht

omit hr in
theorem back_moved {t : mem.Ref} (ht : back s (r.New mem) t ≠ t) : ∃ a, r.New mem a ∧ s a = t ∧ back s (r.New mem) t = a := by
  have hn : mem.New x.world u' t := Classical.byContradiction fun hn => ht (back_other h hn)
  obtain ⟨a, ha, rfl⟩ := h.all t hn
  exact ⟨a, ha, rfl, back_new h ha⟩

theorem back_there {t : mem.Ref} (ht : mem.Has r.world' t) : back s (r.New mem) (s t) = t := by
  by_cases hw : mem.Has r.world t
  · rw [h.old t hw]; exact back_old h (hr.has t ht)
  · exact back_new h ⟨hw, ht⟩

theorem back_value (hF : F.Lawful) {a : M.Value} (ha : Only mem.onValue (mem.Has r.world') a) : mem.onValue (back s (r.New mem)) (mem.onValue s a) = a := by
  rw [hF.value_comp]
  exact ha.same hF.value_id fun t ht => back_there hr h ht

theorem back_cell (hF : F.Lawful) {a : mem.Cell} (ha : Only mem.onCell (mem.Has r.world') a) : mem.onCell (back s (r.New mem)) (mem.onCell s a) = a := by
  rw [hF.cell_comp]
  exact ha.same hF.cell_id fun t ht => back_there hr h ht

/-- spec 002 FR2: what this run has made can be replaced by what the earlier one has made. -/
theorem back_replaces (hF : F.Lawful) (hwhole : mem.Whole x.world) (hrest : mem.rest u' = mem.rest x.world) {o : Past mem} {c : Call mem}
    (hbegan : ∀ t, mem.Has c.began t → mem.Has x.world t) (hmade : ∀ t, r.New mem t → o.made r.f t)
    (honce : ∀ t, r.New mem t → ¬c.reused t) (hsteady : ∀ t, r.New mem t → mem.cell u' t = mem.cell x.world t) : o.Replaces (back s (r.New mem)) c r.f u' u' where
  new t ht := by
    have hn : mem.New x.world u' t := Classical.byContradiction fun hn => ht (back_other h hn)
    exact ⟨Classical.byContradiction fun hb => hn.1 (hbegan t hb), hn.2⟩
  old t ht := by obtain ⟨a, ha, _, e⟩ := back_moved h ht; rw [e]; exact hmade a ha
  same t ht := by
    obtain ⟨a, ha, rfl, e⟩ := back_moved h ht
    rw [e, h.cells a ha, hsteady a ha, (hr.new a ha).1, Option.map_map]
    cases hc : mem.cell r.world' a with
    | none => rfl
    | some c => exact congrArg some (back_cell hr h hF (h.whole.cells hc)).symm
  two t₁ t₂ h₁ h₂ e := by
    obtain ⟨a, _, rfl, e₁⟩ := back_moved h h₁
    obtain ⟨b, _, rfl, e₂⟩ := back_moved h h₂
    rw [e₁, e₂] at e; rw [e]
  once t ht := by obtain ⟨a, ha, _, e⟩ := back_moved h ht; rw [e]; exact honce a ha
  objects t a hb ha := by
    have hx := hbegan t hb
    rw [h.still t hx] at ha
    exact (hwhole.cells ha).same hF.cell_id fun t ht => back_old h ht
  rest := by rw [hrest]; exact hwhole.rest.same hF.rest_id fun t ht => back_old h ht
  others t ht := by
    by_cases hx : mem.Has x.world t
    · rw [h.still t hx]
      cases hc : mem.cell x.world t with
      | none => rfl
      | some c => exact congrArg some ((hwhole.cells hc).same hF.cell_id fun t ht => back_old h ht).symm
    · by_cases hn : mem.Has u' t
      · obtain ⟨a, ha, rfl⟩ := h.all t ⟨hx, hn⟩
        rw [back_new h ha] at ht
        exact absurd (ht ▸ hr.has a ha.2) hx
      · rw [show mem.cell u' t = none from Classical.byContradiction hn]; rfl
  replaced _ _ := rfl
  still := rfl

end

/-! ## Places in which objects are replaced -/

theorem map_code (k : M.Value → M.Value) (f : M.Fn) (p : At M) : (Code P f (p.map k) ↔ Code P f p) ∧ blocksAt (p.map k) = blocksAt p ∧ openAt (p.map k) = openAt p := by
  cases p with
  | inside now => cases now <;> exact ⟨Iff.rfl, rfl, rfl⟩
  | _ => exact ⟨Iff.rfl, rfl, rfl⟩

theorem map_fns (σ : mem.Ref → mem.Ref) (b : List (Layer (Tree.form M))) : layerFns (b.map (·.on mem σ)) = (layerFns b).map fun fp => (fp.1, fp.2.map (mem.onValue σ)) := by
  induction b with
  | nil => rfl
  | cons l b ih => cases l with
    | function f p =>
      show (f, p.map (mem.onValue σ)) :: layerFns (b.map (·.on mem σ)) = _
      rw [ih]; rfl
    | instr g => exact ih

theorem CallsOK.map {ℓ : List (Ran M)} {made : M.Fn → mem.Ref → Prop} {w : M.World} {m : L.Match} {fps : List (M.Fn × At M)} {cs : List (Call mem)}
    {κs : List (Cache M)} (k : M.Value → M.Value) (h : CallsOK L mem P ℓ made w m fps cs κs) :
    CallsOK L mem P ℓ made w m (fps.map fun fp => (fp.1, fp.2.map k)) cs κs := by
  induction h with
  | nil => exact .nil
  | @cons fp _ _ _ _ _ _ h _ ih => exact .cons (h.place ((map_code k fp.1 fp.2).1.2 h.code) (by rw [(map_code (P := P) k fp.1 fp.2).2.1]; exact .refl _)) ih

/-- Whoever waits has none of the objects that are replaced. -/
theorem map_layers (hL : L.Lawful) (hF : F.Lawful) {σ : mem.Ref → mem.Ref} {m n : L.Match} {u u' : M.World} (hn : L.later m n) (hh : ∀ t, mem.Has u t → mem.Has u' t)
    (hσ : ∀ t, mem.Has u t → σ t = t) {b b' : List (Layer (Tree.form M))} (h : Pairs (LayerBoth L mem m u) b b') : Pairs (LayerBoth L mem n u') (b.map (·.on mem σ)) b' := by
  have value {a b : Option M.Value} (h : Maybe (Both L mem m u) a b) : Maybe (Both L mem n u') (a.map (mem.onValue σ)) b := by
    cases h with
    | none => exact .none
    | some hab => exact .some (by rw [hab.2.same hF.value_id hσ]; exact hab.later hL hn hh)
  induction h with
  | nil => exact .nil
  | cons hl _ ih =>
    refine .cons ?_ ih
    cases hl with
    | @function f p q hp =>
      refine .function (p := p.map (mem.onValue σ)) ?_
      cases hp with
      | inside hnow hv => cases hnow with
        | stmts => exact .stmts fun y hy => value (hv y hy)
        | value => exact .value fun y hy => value (hv y hy)
        | given hab => exact .given (value hab) fun y hy => value (hv y hy)
      | ends he =>
        cases he with
        | value hab => exact .ends (.value (by rw [hab.2.same hF.value_id hσ]; exact hab.later hL hn hh))
        | thrown hab => exact .ends (.thrown (by rw [hab.2.same hF.value_id hσ]; exact hab.later hL hn hh))
      | stops => exact .stops
    | instr hw hg => exact .instr (by rw [hg.same hF.waiting_id hσ]; exact hL.waiting_later hn hw) (by rw [hg.same hF.waiting_id hσ]; exact hg.mono hh)

/-! ## The block is skipped -/

section
variable (hL : L.Lawful) (hF : F.Lawful) (hS : L.Sweeps mem) (hP : Setup P) (hfine : Fine P F g₀)
include hL hF hS hP hfine

/-- spec 002 FR2: when a run that remembers skips a block, the run of the source beside it runs the block and replaces what it has made. Then they stand beside each other again. -/
theorem beside_skip {x : Track mem} {m : L.Match} {d d' : Conf (Tree.form M)} {κ₀ : Cache M} {now : List (Cache M)} {left : M.Fn → Cache M → Prop}
    (h : Beside L F P g₀ x m (d, ⟨κ₀ :: now, left⟩)) (hs : Skips Eq κ₀ d d') :
    ∃ x' n, (reusing mem P).Plus x.1 x'.1 ∧ Through P (names x.1.1) x.1 x'.1 ∧ names x'.1.1 = names x.1.1 ∧ Beside L F P g₀ x' n (d', ⟨κ₀ :: now, left⟩) := by
  cases hs with
  | @mk f s body rest around vQ w bQ deps e pQ he hd hsame hpQ =>
  obtain ⟨⟨c, o⟩, ℓ⟩ := x
  obtain ⟨hc, hw⟩ := h
  have hconf := hc.conf
  cases hconf with
  | @function _ p _ u _ bP _ hp hwr hu hb =>
  obtain ⟨v, rfl, hvars⟩ := hp.code'
  have hout : Outside ⟨.function f (.inside (.stmts (.scope s body :: rest)) around v) u, bP⟩ := hw.resolve_right fun hw => hw.top.1 s body rest around v rfl
  obtain ⟨calls, made, kept⟩ := o
  have hcalls := hc.calls
  have hleft := hc.left
  simp only at hcalls hleft
  cases hcalls with
  | @cons _ c₀ _ D _ cs _ hk hks =>
  -- the code of the block
  have hcode := hk.code
  have hfl : ((stmtsBlocks body).isEmpty = true ∧ stmtsFlat body = true) ∧ stmtsFlat rest = true := by
    have := hcode.2.1
    simpa only [nowFlat, stmtsFlat, stmtFlat, Bool.and_eq_true] using this
  have hnil : stmtsBlocks body = [] := List.isEmpty_iff.1 hfl.1.1
  have hblocks : blocksAt (.inside (.stmts (.scope s body :: rest)) around v) = (s, body) :: (stmtsBlocks rest ++ framesBlocks around) := by
    simp only [blocksAt, codeBlocks, nowBlocks, stmtsBlocks, stmtBlocks, hnil, List.cons_append, List.nil_append]
  have hsub : ((s, body) :: (stmtsBlocks rest ++ framesBlocks around)).Sublist (stmtsBlocks (P f).body) := by rw [← hblocks]; exact hcode.1
  have hreach : Later P (first mem g₀) ((begins f s body rest around v u bP, ⟨c₀ :: cs, made, kept⟩), ℓ) := hc.reach
  obtain ⟨hdeps, houts⟩ := hfine.code hreach
  -- the earlier run that the entry is from
  obtain ⟨r, hrℓ, ⟨ve, hve, hgives, hvars'⟩, hrf, hrid, hor⟩ := hk.entries s.id e he
  have hrf : r.f = f := hrf
  subst hrf
  have hnotD : ¬D s.id := hk.begun (s, body) (by rw [hblocks]; exact List.mem_cons_self)
  have hmade : ∀ t, r.New mem t → made r.f t := hor.resolve_right fun h => hnotD h.1
  have hr := hc.runs r hrℓ
  obtain ⟨hrs, hrb⟩ := Prod.mk.inj (eq_of_id (hP.ids r.f) hr.code (hsub.subset List.mem_cons_self) hrid : (r.scope, r.body) = (s, body))
  subst hrs
  subst hrb
  -- its variables were the same
  have hsame : e.deps = deps := hsame.eq
  have hone : ∀ y ∈ dependsOn r.scope, r.vars y = v y := fun y hy => by
    have h₁ : ve y = vQ y := dependencies_eq hve (hsame ▸ hd) y hy
    have h₂ := hvars' y (depends_read hy)
    have h₃ := hvars y (by
      simp only [stmtsReads, stmtReads, List.mem_append]
      exact .inl (.inl (.inr (depends_read hy))))
    have h₄ : r.vars' y = r.vars y := by
      obtain ⟨n, hn⟩ := hr.runs
      obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hy
      exact steps_writes hfl.1.2 hnil hn (hr.deps d hdm).2
    rw [← h₄]
    rw [h₁] at h₂
    revert h₂ h₃
    generalize r.vars' y = a, v y = b, vQ y = c
    intro h₂ h₃
    cases h₂ with
    | none => cases h₃; rfl
    | some h₂ => cases h₃ with | some h₃ => rw [hS.one h₂ h₃.1]
  obtain ⟨hall, hmeets⟩ := hfine.same hreach rfl hrℓ rfl rfl hone
  -- so the block runs in the same way
  let x : Track mem := ((begins r.f r.scope r.body rest around v u bP, ⟨c₀ :: cs, made, kept⟩), ℓ)
  have hinner : ∃ extra, (⟨c₀ :: cs, made, kept⟩ : Past mem).calls = extra ++ (⟨c₀ :: cs, made, kept⟩ : Past mem).calls ∧
      extra.length + 1 = (fns (bodyStart r.f r.body v u)).length := ⟨[], rfl, rfl⟩
  have henter : step P (begins r.f r.scope r.body rest around v u bP) = .next ⟨.function r.f (.inside (.stmts r.body) (frames r.scope rest around) v) u, bP⟩ := rfl
  have hreal {n : Nat} {v' : Vars M} {u' : M.World} (h : Steps P n (bodyStart r.f r.body v u) (bodyEnd r.f v' u')) :
      ∃ o', Goes mem P (n + 1) x.1 (ends r.f r.scope rest around v' u' bP, o') ∧ o'.calls = c₀ :: cs := by
    obtain ⟨d', o', hg, hp, extra, he, hn⟩ := goes_plugged h (alive_end _ _ _) (t := frames r.scope rest around) (below := bP) (f := r.f) (.self (around := []) (.body hfl.1.2 hnil v)) hinner
    have : extra = [] := List.length_eq_zero_iff.1 (by simpa [fns, layerFns, bodyEnd] using hn)
    subst this
    refine ⟨o', .next henter ?_, he⟩
    cases hp with
    | self => exact hg
    | above h => cases h
  obtain ⟨v', u', s, hrun⟩ := rerun hF hr hfl.1.2 hnil (x := x) hall hmeets fun hn t ht => by
    obtain ⟨o', hg, _⟩ := hreal hn
    exact ht _ (goes_later hg ℓ)
  have hrun : Rerun P mem r v u v' u' s := hrun
  obtain ⟨n₂, hn₂⟩ := hrun.steps
  obtain ⟨o', hg, ho'⟩ := hreal hn₂
  have hl : Later P x ((ends r.f r.scope rest around v' u' bP, o'), ℓ) := goes_later hg ℓ
  have hgrow : ∀ t, mem.Has u t → mem.Has u' t := fun t ht => goes_has hF hg ht
  have hrest : mem.rest u' = mem.rest u := (hfine.made hreach rfl hn₂ hg).2
  have hwhole' : mem.Whole u' := by
    have hstart : WholeConf F (bodyStart r.f r.body v u) := by
      refine .function (.stmts fun y hy => ?_) rfl hu .nil
      have hy : y ∈ stmtsReads r.body := by simpa only [framesReads, List.append_nil] using hy
      have := hvars y (by simp only [stmtsReads, stmtReads, List.mem_append]; exact .inl (.inl (.inl hy)))
      revert this
      generalize v y = a, vQ y = b
      intro this
      cases this with
      | none => exact .none
      | some hab => exact .some ⟨rfl, hab.2⟩
    cases steps_whole hF hn₂ hstart with
    | function _ _ h _ => exact h
  -- what it has made is replaced
  have hsteady : ∀ t, r.New mem t → mem.cell u' t = mem.cell u t := fun t ht => (hr.new t ht).2 _ hl
  have honce : ∀ t, r.New mem t → ¬c₀.reused t := fun t ht hre => by
    obtain ⟨r', hr', _, hD, hn'⟩ := hk.reused t hre
    have hne : r ≠ r' := by rintro rfl; exact hnotD hD
    rcases pairwise_two hc.order hrℓ hr' hne with h | h
    · exact hn'.1 (h t ht.2)
    · exact ht.1 (h t hn'.2)
  have hmade' : ∀ t, r.New mem t → o'.made r.f t := fun t ht => (goes_past hg).2 _ t (hmade t ht)
  have hrep : o'.Replaces (back s (r.New mem)) c₀ r.f u' u' := back_replaces (x := x) hr hrun hF hu hrest hk.has hmade' honce hsteady
  generalize hσ : back s (r.New mem) = σ at hrep
  have hold : ∀ t, mem.Has u t → σ t = t := fun t ht => by rw [← hσ]; exact back_old (x := x) hrun ht
  have hmoved : ∀ t, σ t ≠ t → mem.New u u' t ∧ r.New mem (σ t) := fun t ht => by
    rw [← hσ] at ht ⊢
    obtain ⟨a, ha, rfl, e⟩ := back_moved (x := x) hrun ht
    rw [e]; exact ⟨hrun.new a ha, ha⟩
  -- and both are at the same place again
  obtain ⟨n, hn, hworld⟩ := hS.garbage hwr hu hrun.still hrest
  have hafter : VarsRel (Both L mem n u') (framesReads (frames r.scope rest around)) (v'.map (mem.onValue σ)) (vQ.setEach (outputs r.scope) e.gives) := by
    intro y hy
    by_cases hyo : y ∈ outputs r.scope
    · rw [hgives, setEach_same _ _ hyo]
      have h₁ := hrun.vars y (outputs_read hyo)
      have h₂ := hvars' y (outputs_read hyo)
      show Maybe _ ((v' y).map (mem.onValue σ)) (ve y)
      revert h₁ h₂
      generalize r.vars' y = a, v' y = b, ve y = c
      intro h₁ h₂
      cases h₁ with
      | none => cases h₂; exact .none
      | some h₁ =>
        cases h₂ with
        | some h₂ =>
          refine .some ?_
          rw [h₁.1, ← hσ, back_value (x := x) hr hrun hF h₁.2]
          exact ⟨hL.value_later hn h₂, h₁.2.mono fun t ht => hgrow t (hr.has t ht)⟩
    · have hyw : y ∉ stmtsWrites r.body := fun h => hyo (houts y hy h)
      rw [setEach_other _ _ _ hyo]
      show Maybe _ ((v' y).map (mem.onValue σ)) (vQ y)
      rw [steps_writes hfl.1.2 hnil hn₂ hyw]
      have := hvars y (by
        simp only [frames, framesReads, frameReads, stmtsReads, stmtReads, List.mem_append] at hy ⊢
        rcases hy with hy | hy | hy
        · exact .inl (.inl (.inr hy))
        · exact .inl (.inr hy)
        · exact .inr hy)
      revert this
      generalize v y = a, vQ y = b
      intro this
      cases this with
      | none => exact .none
      | some hab => exact .some (by rw [hab.2.same hF.value_id hold]; exact hab.later hL hn hgrow)
  have hpQ : done (vQ.setEach (outputs r.scope) e.gives) (frames r.scope rest around) = .goes pQ := hpQ
  have hturns := done_rel (both_agrees hL hF n u') _ hafter
  rw [hpQ] at hturns
  generalize hpP : done (v'.map (mem.onValue σ)) (frames r.scope rest around) = y at hturns
  cases hturns with
  | @goes pP _ hpp =>
  have hstep : step P (ends r.f r.scope rest around (v'.map (mem.onValue σ)) u' (bP.map (·.on mem σ))) = .next ⟨.function r.f pP u', bP.map (·.on mem σ)⟩ := step_goes hpP
  have hpast : (o'.with σ c₀ cs).after P (ends r.f r.scope rest around (v'.map (mem.onValue σ)) u' (bP.map (·.on mem σ))) = o'.with σ c₀ cs := by
    simp only [ends, Past.after, show (Tree.form M).turn (P r.f) (.inside (.stmts []) (frames r.scope rest around) (v'.map (mem.onValue σ))) = _ from hpP]
  have hl₁ : Later P x ((ends r.f r.scope rest around (v'.map (mem.onValue σ)) u' (bP.map (·.on mem σ)), o'.with σ c₀ cs), ℓ) :=
    .more .here (.replaced ho' hn₂ hg hrep hrℓ rfl rfl hmoved)
  have hl₂ : Later P x ((⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'.with σ c₀ cs), ℓ) := by
    have := hl₁.more (.step hstep)
    rwa [hpast] at this
  have hplus : (reusing mem P).Plus x.1 (⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'.with σ c₀ cs) := by
    refine (goes_star hg fun _ z hz t ht => common_leaves hc (goes_later hz ℓ) t ht).plus
      ⟨(⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'.with σ c₀ cs),
        ⟨(ends r.f r.scope rest around (v'.map (mem.onValue σ)) u' (bP.map (·.on mem σ)), o'.with σ c₀ cs), .objects ho' hrep .nothing, hstep, fun _ _ => rfl, hpast.symm⟩, .here⟩
  have hblocks' : blocksAt (.inside (.stmts []) (frames r.scope rest around) (v'.map (mem.onValue σ))) = stmtsBlocks rest ++ framesBlocks around := rfl
  have hnames : ∀ (b : List (Layer (Tree.form M))), (layerFns (b.map (·.on mem σ))).map (·.1) = (layerFns b).map (·.1) := fun b => by
    rw [map_fns, List.map_map]; rfl
  have hthrough : Through P (r.f :: (layerFns bP).map (·.1)) x.1 (⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'.with σ c₀ cs) := by
    refine (goes_through hg (fun _ z hz t ht => common_leaves hc (goes_later hz ℓ) t ht) fun k z hk hz g h vs w hnow hcall => ?_).trans
      (.reuses ho' hrep (.writes hstep (fun _ _ => rfl) (fun g _ _ _ hnow => by cases hnow) ?_))
    · cases k with
      | zero => cases hz; cases hnow
      | succ k =>
        obtain ⟨cb, hk₁, hk₂⟩ := steps_split (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hk)) hn₂
        obtain ⟨d', o'', hg', hp', _⟩ := goes_plugged hk₁ (alive_steps hk₂ (alive_end _ _ _)) (t := frames r.scope rest around) (below := bP) (f := r.f)
          (.self (around := []) (.body hfl.1.2 hnil v)) hinner
        cases goes_one hz (.next henter hg')
        have hcb : cb.now = .instr g := by
          cases hp' with
          | self => cases hnow
          | above => exact hnow
        exact ⟨hfine.calls hreach hk₁ hcb hcall, plugged_names hp'⟩
    · have h : ∀ o'' : Past mem, o'' = o'.with σ c₀ cs → Through P (r.f :: (layerFns bP).map (·.1)) (⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'')
          (⟨.function r.f pP u', bP.map (·.on mem σ)⟩, o'.with σ c₀ cs) := by rintro _ rfl; exact .here
      exact h _ hpast
  refine ⟨((_, _), ℓ), n, hplus, hthrough, congrArg (r.f :: ·) (hnames bP), ⟨hc.reach.trans P hl₂, fun r' hr' => (hc.runs r' hr').later hF hl₂, hc.order, ?_, ?_, ?_, ?_⟩, .inl ?_⟩
  · exact .function hpp hworld hwhole' (map_layers hL hF hn hgrow hold hb)
  · have hmade'' : ∀ f t, made f t → (o'.with σ c₀ cs).made f t := (goes_past hg).2
    have hkc := hk.later hL (ℓ' := ℓ) (fun _ h => h) hmade'' hgrow hn
    have hcode' : Code P r.f (.inside (.stmts []) (frames r.scope rest around) (v'.map (mem.onValue σ))) :=
      ⟨by rw [hblocks']; exact (List.sublist_cons_self _ _).trans hsub, rfl, framesFlat_cons.2 ⟨rfl, framesFlat_cons.2 ⟨hfl.2, hcode.2.2⟩⟩⟩
    have hturn := hcode'.turn (p' := pP) hpP fun _ _ _ _ _ e => by cases e
    have hks' := (hks.later hL (ℓ' := ℓ) (fun _ h => h) hmade'' hgrow hn).map (mem.onValue σ)
    rw [← map_fns] at hks'
    refine .cons (D := fun i => D i ∨ i = r.scope.id) ⟨hturn.1, fun b hb h => ?_, fun t ht => ?_, fun i e he => ?_, hkc.has⟩ hks'
    · have hb' := hturn.2.1.subset hb
      rw [hblocks'] at hb'
      rcases h with h | h
      · exact hk.begun b (by rw [hblocks]; exact List.mem_cons_of_mem _ hb') h
      · exact other_id hP hsub b hb' h
    · rcases ht with ht | ⟨t', ht', rfl⟩
      · obtain ⟨r', hr', h₁, h₂, h₃⟩ := hk.reused t ht; exact ⟨r', hr', h₁, .inl h₂, h₃⟩
      · exact ⟨r, hrℓ, rfl, .inr rfl, (hmoved t' ht').2⟩
    · obtain ⟨r', hr', h₁, h₂, h₃, h₄⟩ := hkc.entries i e he
      exact ⟨r', hr', h₁, h₂, h₃, h₄.imp_right fun h => ⟨.inl h.1, h.2⟩⟩
  · exact hleft.later hL (fun _ h => h) (goes_past hg).2 hn
  · intro t ht
    rcases ht with ht | ⟨t', ht', rfl⟩
    · exact hc.kept t (by have := (goes_past hg).1; exact this ▸ ht)
    · exact ⟨r, hrℓ, (hmoved t' ht').2⟩
  · refine left_outside (P := P) (rest := rest) (around := around) (f := r.f) ⟨hfl.2, hcode.2.2⟩ (hout (r.f, _) List.mem_cons_self) (fun fp hfp => ?_)
      (.goes (.done hpP))
    rw [map_fns] at hfp
    obtain ⟨fp, hfp', rfl⟩ := List.mem_map.1 hfp
    obtain ⟨h₁, _, h₂⟩ := map_code (P := P) (mem.onValue σ) fp.1 fp.2
    exact ⟨h₂.trans (hout fp (List.mem_cons_of_mem _ hfp')), h₁.2 (hks.code fp hfp')⟩

end

end ReactCompiler.Blocks
