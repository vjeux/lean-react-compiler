import ReactCompiler.Blocks.Renders
import ReactCompiler.Blocks.Steady
import ReactCompiler.Blocks.Safe

/-!
# What holds in every state of a run

Every render that is running stands right (`Stands`), and nobody changes what blocks have made that have run (`Settled`). This stays so with each step (`right_writes`), also when what a
block has made is replaced (`right_replaces`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

/-! ## Code without blocks -/

mutual
theorem stmt_plain : ∀ s : Stmt M.Op M.Ask, stmtBlocks s = [] → stmtFlat s = true
  | .instr _, _ => rfl
  | .terminal t _ _ _, h => terminal_plain t h
  | .scope _ _, h => by cases h
  | .prunedScope _ body, h => stmts_plain body h
theorem stmts_plain : ∀ ss : List (Stmt M.Op M.Ask), stmtsBlocks ss = [] → stmtsFlat ss = true
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 (show stmtBlocks s ++ stmtsBlocks ss = [] from h)
    simp only [stmtsFlat, stmt_plain s h₁, stmts_plain ss h₂, Bool.and_self]
theorem terminal_plain : ∀ t : Terminal M.Op M.Ask, terminalBlocks t = [] → terminalFlat t = true
  | .break _ _, _ | .continue _ _, _ | .return _, _ | .throw _, _ => rfl
  | .switch _ _ cases, h => cases_plain cases h
  | .doWhile b _ _, h | .while _ _ b, h | .for _ _ _ _ b, h | .forOf _ _ _ b, h | .forIn _ _ b, h => by
    have h : stmtsBlocks b = [] := h
    simp only [terminalFlat, h, List.isEmpty_nil, stmts_plain b h, Bool.and_self]
  | .label b, h => stmts_plain b h
  | .if _ _ y none, h => by
    have h₁ := (List.append_eq_nil_iff.1 (show stmtsBlocks y ++ [] = [] from h)).1
    simp only [terminalFlat, stmts_plain y h₁, Bool.and_self]
  | .if _ _ y (some n), h => by
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 (show stmtsBlocks y ++ stmtsBlocks n = [] from h)
    simp only [terminalFlat, stmts_plain y h₁, stmts_plain n h₂, Bool.and_self]
  | .try b _ c, h => by
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 (show stmtsBlocks b ++ stmtsBlocks c = [] from h)
    simp only [terminalFlat, stmts_plain b h₁, stmts_plain c h₂, Bool.and_self]
theorem cases_plain : ∀ cs : List (Case M.Op M.Ask), casesBlocks cs = [] → casesFlat cs = true
  | [], _ => rfl
  | ⟨_, b⟩ :: cs, h => by
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 (show stmtsBlocks b ++ casesBlocks cs = [] from h)
    simp only [casesFlat, stmts_plain b h₁, cases_plain cs h₂, Bool.and_self]
end

theorem FreeAt.map (k : M.Value → M.Value) {p : At M} (h : FreeAt p) : FreeAt (p.map k) := by
  cases p with
  | inside now => cases now <;> exact h
  | _ => exact h

/-! ## The functions that are in a run -/

/-- The function `f` waits in these layers, with `k` layers below it. -/
def Waits (k : Nat) (f : M.Fn) : List (Layer (Tree.form M)) → Prop
  | [] => False
  | l :: b => (∃ p, l = .function f p ∧ b.length = k) ∨ Waits k f b

/-- The function `f` is in the run, with `k` layers below it. -/
def LayerAt (k : Nat) (f : M.Fn) (c : Conf (Tree.form M)) : Prop := (∃ p w, c.now = .function f p w ∧ c.below.length = k) ∨ Waits k f c.below

theorem Waits.less {k : Nat} {f : M.Fn} : ∀ {b : List (Layer (Tree.form M))}, Waits k f b → k < b.length
  | l :: b, h => by
    rcases h with ⟨_, _, h⟩ | h
    · simp only [List.length_cons]; omega
    · have := Waits.less h; simp only [List.length_cons]; omega

theorem LayerAt.less {k : Nat} {f : M.Fn} {c : Conf (Tree.form M)} (h : LayerAt k f c) : k ≤ c.below.length := by
  rcases h with ⟨_, _, _, h⟩ | h
  · omega
  · exact Nat.le_of_lt h.less

/-- A function that is in the run was there before, or was called just now. -/
theorem layer_before {k : Nat} {f : M.Fn} {c c' : Conf (Tree.form M)} (hs : Writes P c c') (h : LayerAt k f c') : LayerAt k f c ∨
    ∃ g vs w b, c = ⟨.instr g, b⟩ ∧ M.step g = .calls f vs w ∧ c' = ⟨.function f ((Tree.form M).enter (P f) vs) w, .instr g :: b⟩ ∧ k = (Layer.instr (F := Tree.form M) g :: b).length := by
  have back {e w b} {now : Now (Tree.form M)} (hb : goesBack P e w b = .next c') (h : LayerAt k f c') : LayerAt k f ⟨now, b⟩ := by
    cases b with
    | nil => cases hb
    | cons l b => cases l with
      | function f' p =>
        cases hb
        rcases h with ⟨q, u, hq, hk⟩ | h
        · cases hq; exact .inr (.inl ⟨p, rfl, hk⟩)
        · exact .inr (.inr h)
      | instr g =>
        cases hb
        rcases h with ⟨q, u, hq, hk⟩ | h
        · cases hq
        · exact .inr (.inr h)
  cases writes_moves hs with
  | @goes f' p p' w b hp =>
    rcases h with ⟨q, u, hq, hk⟩ | h
    · cases hq; exact .inl (.inl ⟨p, w, rfl, hk⟩)
    · exact .inl (.inr h)
  | @runs f' p op vs w b hp =>
    rcases h with ⟨q, u, hq, hk⟩ | h
    · cases hq
    · rcases h with ⟨q, hq, hk⟩ | h
      · cases hq; exact .inl (.inl ⟨p, w, rfl, hk⟩)
      · exact .inl (.inr h)
  | returns _ hb => exact .inl (back hb h)
  | next | gets =>
    rcases h with ⟨q, u, hq, hk⟩ | h
    · cases hq
    · exact .inl (.inr h)
  | @calls g f' vs w b hg =>
    rcases h with ⟨q, u, hq, hk⟩ | h
    · cases hq; exact .inr ⟨g, vs, w, b, rfl, hg, rfl, hk.symm⟩
    · rcases h with ⟨q, hq, hk⟩ | h
      · cases hq
      · exact .inl (.inr h)
  | ends _ hb => exact .inl (back hb h)

section
variable (P) (G : M.Fn → Guide M.Op M.Ask) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool) (F : Footing mem) (g : M.Going)

/-- Nobody changes this object from here on: that is known, or it was made by a region of a render that is still running, and the region is over. -/
def Settled (x : State (F := Tree.form M) mem) (ns : List (Note mem (Tree.form M))) (t : mem.Ref) : Prop :=
  Fixed P x t ∨ ∃ κ here sites n f p k i, render f ∧ Stands P G role render F κ here sites n f p k x ns ∧ κ t = some i ∧ RegionOver here sites p i ∧ i ∉ (G f).lent

/-- What holds in every state of a run. -/
structure Right (z : Track mem) (ns : List (Note mem (Tree.form M))) : Prop where
  told : Told P (roleAt role) g z.1 ns
  layered : Layered (isFunction z.1.1.now) z.1.1.below
  whole : WholeConf F z.1.1
  stands : ∀ {k f}, LayerAt k f z.1.1 → render f → ∃ κ here sites n p, Stands P G role render F κ here sites n f p k z.1 ns
  log : ∀ r ∈ z.2, ∀ t, r.New mem t → Settled P G role render F z.1 ns t
  kept : ∀ t, z.1.2.kept t → ∃ r ∈ z.2, r.New mem t
  there : ∀ h t, z.1.2.made h t → mem.Has z.world t
  /-- Only renders have blocks. -/
  plain : ∀ fp ∈ fns z.1.1, ¬render fp.1 → FreeAt fp.2
  /-- What is known of the blocks that have run: what belonged to them had no value when they began. -/
  runs : ∀ r ∈ z.2, render r.f ∧ (∀ x, (G r.f).home x = some r.scope.id → r.vars x = none) ∧
    ∃ p b o, After P (⟨.instr g, []⟩, .none mem) (⟨.function r.f p r.world, b⟩, o) ∧ After P (⟨.function r.f p r.world, b⟩, o) z.1

end

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render R g)
  (hcheck : ∀ f, render f → Passes (role f) (G f) (P f))
include hF K hcheck

theorem settled_writes {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) (hw : WholeConf F x.1) {t : mem.Ref} (h : Settled P G role render F x ns t)
    {c : Conf (Tree.form M)} (hs : Writes P x.1 c) : mem.cell (c.world mem) t = mem.cell (x.1.world mem) t := by
  rcases h with h | ⟨κ, here, sites, n, f, p, k, i, hf, hst, hi, ho, hl⟩
  · exact h _ .here c hs
  · exact stands_same hF K hcheck hT hw hf hst hs hi ho hl

theorem settled_next {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) (hlay : Layered (isFunction x.1.now) x.1.below)
    (hw : WholeConf F x.1) {t : mem.Ref} (h : Settled P G role render F x ns t) {c : Conf (Tree.form M)} (hs : Writes P x.1 c) (hk : x.2.Leaves x.1 c) :
    Settled P G role render F (c, x.2.after P x.1) (notes P (roleAt role) x (c, x.2.after P x.1) ns) t := by
  rcases h with h | ⟨κ, here, sites, n, f, p, k, i, hf, hst, hi, ho, hl⟩
  · exact .inl (Fixed.later h (.more .here (.writes hs hk)))
  · rcases stands_writes hF K hcheck hT hlay hw hf hst hs hk with ⟨κ', here', sites', n', p', hst', _, he⟩ | ⟨_, he⟩
    · rcases (he t i hi ho hl).2 with h | h
      · exact .inr ⟨κ', here', sites', n', f, p', k, i, hf, hst', h.1, h.2, hl⟩
      · exact .inl h
    · exact .inl (he t i hi).2

omit hF K hcheck in
/-- Nothing in it has an object that isn't there, also after a step that waited for something. -/
theorem whole_writes (hF : F.Lawful) {c c' : Conf (Tree.form M)} (h : WholeConf F c) (hs : Writes P c c') : WholeConf F c' := by
  rcases hs with hs | ⟨g', k, x, hs, hx⟩
  · exact steps_whole hF (.succ hs .zero) h
  · have := step_both (Likeness.equal_lawful M) hF (P := P) h
    rw [hs] at this
    cases this with
    | needs hs' _ hk =>
      rw [hs] at hs'; cases hs'
      rcases hk x with ⟨h₁, _⟩ | ⟨c₁, c₂, _, h₁, h₂, _, h₃⟩
      · rw [hx] at h₁; cases h₁
      · rw [hx] at h₁ h₂; cases h₁; cases h₂; exact h₃
    | stops hs' => rw [hs] at hs'; cases hs'

omit K in
/-- A render begins. -/
theorem render_begins {x : State (F := Tree.form M) mem} {f : M.Fn} {vs : List M.Value} {w : M.World} {b : List (Layer (Tree.form M))} {o : Past mem} (hf : render f)
    (hw : mem.Whole w) (hvs : ∀ v ∈ vs, Only mem.onValue (mem.Has w) v) (hmade : ∀ h t, o.made h t → mem.Has w t)
    (hx : After P x (⟨.function f ((Tree.form M).enter (P f) vs) w, b⟩, o)) :
    TopAt P G role render (fun _ => none) {} [] ⟨f, fun _ => False, x, none⟩ f ((Tree.form M).enter (P f) vs) w (⟨.function f ((Tree.form M).enter (P f) vs) w, b⟩, o) := by
  obtain ⟨hflat, ⟨_, hone⟩, hhome, _, hok⟩ := check_holds hcheck hf
  have hR := reached_allows (M := M) hF (fun _ : mem.Ref => none) w
  have hvars (H : Nat → Prop) : VarsOK (G f) (Reached mem (fun _ => none) w) H (Vars.empty.setAll ((P f).context.map Place.decl ++ (P f).params.map (·.place.decl)) vs) := by
    have : ∀ (xs : List Nat), (∀ x ∈ xs, (G f).home x = none) → ∀ (vs : List M.Value) (v : Vars M), VarsOK (G f) (Reached mem (fun _ => none) w) H v →
        (∀ u ∈ vs, Only mem.onValue (mem.Has w) u) → VarsOK (G f) (Reached mem (fun _ => none) w) H (v.setAll xs vs) := by
      intro xs
      induction xs with
      | nil => exact fun _ _ _ h _ => h
      | cons y xs ih =>
        intro hxs vs v h hvs
        refine ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) _ _ (h.set hR (r := []) (fun u hu => ?_) (fun b hb => by cases hb) fun _ _ c hc => by
          rw [hxs y List.mem_cons_self] at hc; cases hc) fun u hu => hvs u (List.mem_of_mem_tail hu)
        cases vs with
        | nil => cases hu
        | cons a vs => cases hu; exact (hvs _ List.mem_cons_self).mono fun _ h => ⟨h, fun b hb => by cases hb⟩
    refine this _ (fun x hx => ?_) vs _ (fun _ _ h => by cases h) hvs
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hhome a (List.mem_append_left _ ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hhome a.place (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  have hsub : (stmtsBlocks (P f).body ++ []).Sublist (stmtsBlocks (P f).body) := by rw [List.append_nil]; exact .refl _
  refine ⟨rfl, rfl, ⟨⟨⟨[], [], fun _ h => h, fun _ h => h, hok⟩, trivial, rfl⟩, hvars _, fun _ _ e => by cases e⟩, ⟨hsub, hflat, rfl⟩, ?_, fun h => (by cases h), fun h => h.elim,
    fun _ hm => ⟨rfl, hmade _ _ hm⟩, fun h => h.elim, hw, fun c hc => ?_, fun b hb => ⟨fun _ => nofun, fun σ hσ e => ?_⟩, hx, ?_⟩
  · exact ⟨fun hx _ => (hw.cells hx).mono fun _ _ _ h => (by cases h), hw.rest.mono fun _ _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
  · have hc : c = 0 ∨ c ∈ stmtsRegions (P f).body := by
      have : c ∈ 0 :: stmtsRegions (P f).body ++ [] := hc
      simpa only [List.append_nil, List.mem_cons] using this
    rcases hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  · cases List.mem_singleton.1 hσ
    have := hone b (hsub.subset hb)
    have e : 0 = b.1.id := e
    omega
  · obtain ⟨S, hS⟩ := (hcheck f hf).known
    exact ⟨S, _, hS, (P f).draws.enter vs, Onward.known hS.start fun _ h => by cases h⟩

/-- What stands for other objects is not changed by the next step. -/
theorem right_leaves {c : Conf (Tree.form M)} {o : Past mem} {ℓ : List (Ran M)} {ns : List (Note mem (Tree.form M))} (h : Right P G role render F g ((c, o), ℓ) ns) {c' : Conf (Tree.form M)}
    (hs : Writes P c c') : o.Leaves c c' := fun t ht => by
  obtain ⟨r, hr, hn⟩ := h.kept t ht
  exact settled_writes hF K hcheck h.told h.whole (h.log r hr t hn) hs

/-- Each step keeps all of this. -/
theorem right_writes (hplain : ∀ f, ¬render f → stmtsBlocks (P f).body = []) {c : Conf (Tree.form M)} {o : Past mem} {ℓ : List (Ran M)} {ns : List (Note mem (Tree.form M))} (h : Right P G role render F g ((c, o), ℓ) ns) {c' : Conf (Tree.form M)}
    (hs : Writes P c c') : Right P G role render F g ((c', o.after P c), ℓ) (notes P (roleAt role) (c, o) (c', o.after P c) ns) := by
  have hk := right_leaves hF K hcheck h hs
  refine ⟨.writes h.told hs hk, layered_writes h.layered hs, whole_writes hF h.whole hs, fun {k f} hl hf => ?_, fun r hr t ht => settled_next hF K hcheck h.told h.layered h.whole (h.log r hr t ht) hs hk,
    fun t ht => h.kept t (by have := Past.kept_after P o c; exact this ▸ ht), fun f t ht => ?_, ?_, fun r hr => ?_⟩
  · rcases layer_before hs hl with hl' | ⟨g', vs, w, b, rfl, hg', rfl, rfl⟩
    · obtain ⟨κ, here, sites, n, p, hst⟩ := h.stands hl' hf
      rcases stands_writes hF K hcheck h.told h.layered h.whole hf hst hs hk with ⟨κ', here', sites', n', p', hst', _⟩ | ⟨hlt, _⟩
      · exact ⟨κ', here', sites', n', p', hst'⟩
      · exact absurd hl.less (Nat.not_le.2 hlt)
    · have hw : mem.Whole w ∧ ∀ v ∈ vs, Only mem.onValue (mem.Has w) v := by
        have := h.whole
        cases this with
        | instr _ hu _ => exact ⟨(hF.calls_whole hu hg').1, (hF.calls_whole hu hg').2.1⟩
      have hnotes : notes P (roleAt role) (⟨.instr g', b⟩, o) (⟨.function f ((Tree.form M).enter (P f) vs) w, .instr g' :: b⟩, o.after P ⟨.instr g', b⟩) ns =
          ⟨f, fun _ => False, (⟨.function f ((Tree.form M).enter (P f) vs) w, .instr g' :: b⟩, o.after P ⟨.instr g', b⟩), none⟩ :: ns := by simp only [notes, hg']
      rw [hnotes]
      refine ⟨_, _, _, _, _, .top (render_begins hF hcheck hf hw.1 hw.2 (fun h' t ht => ?_) .here) rfl⟩
      have : (o.after P ⟨.instr g', b⟩).made = o.made := by simp only [Past.after, hg']
      rw [this] at ht
      exact hF.step_has (by rw [hg']; rfl) (h.there h' t ht)
  · rcases after_made ht with ht | ⟨p, u, b, e, c₁, cs, rfl, _, _, _, ht⟩
    · exact writes_has hF hs (h.there f t ht)
    · exact writes_has hF hs ht
  · rcases hs with hs | ⟨g', k, x, hs, hx⟩
    · refine fns_step (S := fun f p => ¬render f → FreeAt p) h.plain hs (fun _ f vs _ _ _ hf => ⟨?_, rfl, stmts_plain _ (hplain f hf), rfl⟩) (fun f p w p' hn ht hf => ?_)
        fun _ p e h hf => (h hf).after e
      · show stmtsBlocks (P f).body ++ [] = []; rw [hplain f hf]; rfl
      · obtain ⟨now, b⟩ := c
        simp only at hn; subst hn
        exact (h.plain (f, p) List.mem_cons_self hf).turn ht
    · obtain ⟨hnow, l, _, rfl⟩ := needs_now hs
      obtain ⟨g'', _, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨now, b⟩ := c
      simp only at hnow; subst hnow
      exact h.plain
  · obtain ⟨h₁, h₂, p, b, o', h₃, h₄⟩ := h.runs r hr
    exact ⟨h₁, h₂, p, b, o', h₃, h₄.more (.writes hs hk)⟩

omit hF K hcheck in
/-- At the beginning. -/
theorem right_start (hw : F.whole g) : Right P G role render F g (first mem g) [] where
  told := .start
  layered := trivial
  whole := .instr rfl hw .nil
  stands := by
    rintro k f (⟨p, w, h, _⟩ | h) _
    · cases h
    · exact h.elim
  log _ h := by cases h
  kept _ h := h.elim
  there _ _ h := h.elim
  plain _ h := by cases h
  runs _ h := by cases h

end

/-! ## Objects are replaced -/

theorem PlaceOK.map {G : Guide M.Op M.Ask} {role : Action M.Op → Role} {blocks all : List Nat} {R : List Nat → M.Value → Prop} {H : Nat → Prop} {k : M.Value → M.Value} (hk : ∀ r v, R r v → R r (k v))
    (hu : k M.undefined = M.undefined) {here : Site} {sites : List Site} {p : At M} (h : PlaceOK G role blocks all R H here sites p) :
    PlaceOK G role blocks all R H here sites (p.map k) := by
  cases p with
  | ends | stops => trivial
  | inside now around v =>
    obtain ⟨⟨hn, ha⟩, hv, hg⟩ := h
    have hv' : VarsOK G R H (v.map k) := fun x a hx => by
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 (show (v x).map k = some a from hx)
      exact ⟨hk _ b (hv x b hb).1, (hv x b hb).2⟩
    cases now with
    | given short a =>
      refine ⟨⟨fun hs => by show a.map k = _; rw [hn hs]; exact congrArg some hu, ha⟩, hv', fun s b e => ?_⟩
      have e : Tree.Now.given short (a.map k) = Tree.Now.given s (some b) := e
      cases a with
      | none => cases e
      | some a => cases e; obtain ⟨r, h₁, h₂⟩ := hg short a rfl; exact ⟨r, h₁, hk _ a h₂⟩
    | stmts | value => exact ⟨⟨hn, ha⟩, hv', fun _ _ e => by cases e⟩

theorem map_regions (k : M.Value → M.Value) (here : Site) (sites : List Site) (p : At M) : placeRegions here sites (p.map k) = placeRegions here sites p ∧
    leftRegions here sites (p.map k) = leftRegions here sites p := by
  cases p with
  | inside now => cases now with
    | stmts ss => cases ss <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem AtRel.map {R R' : M.Value → M.Value → Prop} {k : M.Value → M.Value} (hk : ∀ a b, R a b → R' (k a) (k b)) {p q : At M} (h : AtRel R p q) : AtRel R' (p.map k) (q.map k) := by
  have value {a b : Option M.Value} (h : Maybe R a b) : Maybe R' (a.map k) (b.map k) := by
    cases h with
    | none => exact .none
    | some h => exact .some (hk _ _ h)
  cases h with
  | inside hn hv =>
    cases hn with
    | stmts => exact .stmts fun x hx => value (hv x hx)
    | value => exact .value fun x hx => value (hv x hx)
    | given h => exact .given (value h) fun x hx => value (hv x hx)
  | ends he =>
    cases he with
    | value h => exact .ends (.value (hk _ _ h))
    | thrown h => exact .ends (.thrown (hk _ _ h))
  | stops => exact .stops

section
variable {σ : mem.Ref → mem.Ref}

theorem HoldsAt.map (hF : F.Lawful) {S : mem.Ref → Prop} (hσ : ∀ t, S t → S (σ t)) {p : At M} (h : HoldsAt mem S p) : HoldsAt mem S (p.map (mem.onValue σ)) :=
  AtRel.map (fun _ _ h => ⟨by rw [h.1], hF.value_image h.2 hσ⟩) h

theorem layered_map (σ : mem.Ref → mem.Ref) : ∀ (i : Bool) (b : List (Layer (Tree.form M))), Layered i b → Layered i (b.map (·.on mem σ))
  | _, [], _ => by unfold Layered; trivial
  | true, .instr _ :: b, h => layered_map σ false b h
  | false, .function _ _ :: b, h => layered_map σ true b h
  | true, .function _ _ :: _, h => h
  | false, .instr _ :: _, h => h

theorem waits_map {k : Nat} {f : M.Fn} : ∀ {b : List (Layer (Tree.form M))}, Waits k f (b.map (·.on mem σ)) → Waits k f b
  | [], h => h
  | l :: b, h => by
    rcases h with ⟨p, hp, hk⟩ | h
    · cases l with
      | function f' p' => cases hp; exact .inl ⟨p', rfl, by simpa using hk⟩
      | instr => cases hp
    · exact .inr (waits_map h)

theorem layer_map (hF : F.Lawful) {S : mem.Ref → Prop} (hσ : ∀ t, S t → S (σ t)) {l : Layer (Tree.form M)} (h : HoldsLayer mem S l) : HoldsLayer mem S (l.on mem σ) := by
  cases l with
  | function => exact HoldsAt.map hF hσ h
  | instr => exact hF.waiting_image h hσ

theorem whole_map (hF : F.Lawful) {f : M.Fn} {p : At M} {w : M.World} {b : List (Layer (Tree.form M))} (hσ : ∀ t, mem.Has w t → mem.Has w (σ t))
    (h : WholeConf F ⟨.function f p w, b⟩) : WholeConf F ⟨.function f (p.map (mem.onValue σ)) w, b.map (·.on mem σ)⟩ := by
  have hk : ∀ a b, Both (.equal M) mem () w a b → Both (.equal M) mem () w (mem.onValue σ a) (mem.onValue σ b) := fun a b h => ⟨by rw [show a = b from h.1]; rfl, hF.value_image h.2 hσ⟩
  cases h with
  | function hp _ hu hb =>
    refine .function (AtRel.map hk hp) rfl hu ?_
    have : ∀ {b b' : List (Layer (Tree.form M))}, Pairs (LayerBoth (.equal M) mem () w) b b' → Pairs (LayerBoth (.equal M) mem () w) (b.map (·.on mem σ)) (b'.map (·.on mem σ)) := by
      intro b b' h
      induction h with
      | nil => exact .nil
      | cons h _ ih =>
        refine .cons ?_ ih
        cases h with
        | function h => exact .function (AtRel.map hk h)
        | instr h hg => cases h; exact .instr rfl (hF.waiting_image hg hσ)
    exact this hb

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} (hF : F.Lawful)
  {f₁ : M.Fn} {p₁ : At M} {w : M.World} {b₁ : List (Layer (Tree.form M))} {o : Past mem} {c : Call mem} {cs : List (Call mem)} (hr₁ : render f₁) (hc : o.calls = c :: cs)
  (h : o.Replaces σ c f₁ w w)
include hF hr₁ hc h

/-- When objects are replaced that the call on top has made, each render still stands at the same code, with the same marks. -/
theorem stands_replaces {ns : List (Note mem (Tree.form M))} {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {k : Nat}
    (hst : Stands P G role render F κ here sites n f p k (⟨.function f₁ p₁ w, b₁⟩, o) ns) :
    ∃ p', Stands P G role render F κ here sites n f p' k (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs) ns ∧
      leftRegions here sites p' = leftRegions here sites p := by
  have hstep : After P (⟨.function f₁ p₁ w, b₁⟩, o) (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs) := .more .here (.reuses hc h)
  cases hst with
  | top ht hk =>
    have hcell : ∀ r, mem.cell w (σ r) = (mem.cell w r).map (mem.onCell σ) := fun r => by
      by_cases hs : σ r = r
      · rw [hs]; exact h.others r hs
      · exact h.same r hs
    refine ⟨p₁.map (mem.onValue σ), .top ?_ (by simpa using hk), (map_regions _ _ _ _).2⟩
    have hblocks := (map_code (P := P) (mem.onValue σ) f₁ p₁).2.1
    have himage : ∀ r t, mem.Has w t ∧ Allowed κ r t → mem.Has w (σ t) ∧ Allowed κ r (σ t) := fun r t hh => by
      by_cases hs : σ t = t
      · rw [hs]; exact hh
      · obtain ⟨hk, ht'⟩ := ht.made hr₁ (h.old t hs)
        exact ⟨ht', fun b hb => by rw [hk] at hb; cases hb⟩
    refine ⟨ht.fn, ht.now, (ht.seen.map (fun r v hv => hF.value_image hv (himage r)) (hF.undefined σ)).mono (fun _ _ h => h) (fun b hb b' hb' => hb b' (hblocks ▸ hb')), (map_code _ _ _).1.2 ht.code, ht.heap, ht.own, fun ho hk => Fixed.later (ht.fixed ho hk) hstep,
      ht.made, ht.mine, ht.whole, fun b hb => ht.regions b (by rw [(map_regions _ _ _ _).1] at hb; exact hb), fun b hb => ht.fresh b (hblocks ▸ hb), ht.since.trans hstep, ?_⟩
    obtain ⟨S, q, hS, hq, hkn⟩ := ht.known
    exact ⟨S, _, hS, (P f₁).draws.map _ hq, known_map hF hcell (fun t ht' => by
        by_cases hs : σ t = t
        · rw [hs]; exact ht'
        · exact (ht.made hr₁ (h.old t hs)).2)
      (fun t ht hn => by
        have := (himage [] t ⟨ht, fun b hb => by rw [hn] at hb; cases hb⟩).2
        cases hk : κ (σ t) with
        | none => rfl
        | some c => cases this c hk) hkn⟩
  | @works op vs w₀ y above b _ _ hw hi hk =>
    have hconf := hw.conf
    simp only at hconf
    subst hconf
    have hold : ∀ t, mem.Has w₀ t → σ t = t := fun t ht => Classical.byContradiction fun hs => by
      obtain ⟨as, bs, hcs, hlen, hcw⟩ := hi.calls
      cases as with
      | nil => cases hlen
      | cons a as =>
        rw [hcs] at hc; cases hc
        exact hcw c List.mem_cons_self t ht (h.new t hs).1
    have himage : ∀ t, with_ mem (Given κ w₀ vs) w₀ w t → with_ mem (Given κ w₀ vs) w₀ w (σ t) := fun t ht => by
      by_cases hs : σ t = t
      · rw [hs]; exact ht
      · rcases hw.made hr₁ (h.old t hs) with hm | ⟨_, hn, hh⟩
        · exact .inl (.inl (hw.top.made hr₁ hm).1)
        · exact .inr ⟨hn, hh⟩
    have hsame : p.map (mem.onValue σ) = p := by
      obtain ⟨args, k, targets, around, v, rfl, _⟩ := runs_place hw.runs
      exact hw.top.seen.map_same fun r v hv => hv.same hF.value_id fun t ht => hold t ht.1
    have hbelow : (above ++ Layer.function f p :: b).map (·.on mem σ) = above.map (·.on mem σ) ++ .function f p :: b.map (·.on mem σ) := by
      rw [List.map_append, List.map_cons]
      have : Layer.on mem σ (.function f p) = .function (F := Tree.form M) f p := congrArg (Layer.function (F := Tree.form M) f) hsame
      rw [this]
    have hcount : fns (⟨.function f₁ (p₁.map (mem.onValue σ)) w, above.map (·.on mem σ)⟩ : Conf (Tree.form M)) =
        (fns (⟨.function f₁ p₁ w, above⟩ : Conf (Tree.form M))).map fun fp => (fp.1, fp.2.map (mem.onValue σ)) := by
      show (f₁, p₁.map (mem.onValue σ)) :: layerFns (above.map (·.on mem σ)) = _
      rw [map_fns]; rfl
    refine ⟨p, .works (above := above.map (·.on mem σ)) (b := b.map (·.on mem σ)) ⟨hw.now, hw.start, hw.top, hw.runs, hw.after.trans hstep, hw.began.imp fun _ h => ⟨h.1, h.2.trans hstep⟩, hbelow, HoldsAt.map hF himage hw.holds,
      fun l hl => ?_, hw.stays, hw.has, hw.changes, hw.made, hw.kept, hw.given⟩ ⟨?_, ?_, fun hh fp hfp => ?_⟩ (by simpa using hk), rfl⟩
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
      exact layer_map hF himage (hw.layers l hl')
    · obtain ⟨a, r, hns, hlen⟩ := hi.notes
      exact ⟨a, r, hns, by rw [hlen]; simp only [count, hcount, List.length_map]⟩
    · obtain ⟨as, bs, hcs, hlen, hcw⟩ := hi.calls
      cases as with
      | nil => cases hlen
      | cons a as =>
        rw [hcs] at hc; cases hc
        refine ⟨⟨c.began, _⟩ :: as, bs, rfl, by rw [List.length_cons, ← List.length_cons (a := c), hlen]; simp only [count, hcount, List.length_map], fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact hcw c List.mem_cons_self
        · exact hcw c' (List.mem_cons_of_mem _ hc')
    · rw [hcount] at hfp
      obtain ⟨fp, hfp', rfl⟩ := List.mem_map.1 hfp
      exact hi.alone hh fp hfp'

theorem settled_replaces {ns : List (Note mem (Tree.form M))} {t : mem.Ref} (hs : Settled P G role render F (⟨.function f₁ p₁ w, b₁⟩, o) ns t) :
    Settled P G role render F (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs) ns t := by
  have hstep : After P (⟨.function f₁ p₁ w, b₁⟩, o) (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs) := .more .here (.reuses hc h)
  rcases hs with hf | ⟨κ, here, sites, n, f, p, k, i, hf, hst, hi, ho, hl⟩
  · exact .inl (Fixed.later hf hstep)
  · obtain ⟨p', hst', hp'⟩ := stands_replaces hF hr₁ hc h hst
    exact .inr ⟨κ, here, sites, n, f, p', k, i, hf, hst', hi, ho.less (by rw [hp']; exact fun _ h => h), hl⟩

/-- All of it still holds when objects of the call on top are replaced by what an earlier run of a block has made. -/
theorem right_replaces {g : M.Going} {ℓ : List (Ran M)} {ns : List (Note mem (Tree.form M))} (hz : Right P G role render F g ((⟨.function f₁ p₁ w, b₁⟩, o), ℓ) ns) {r : Ran M} (hr : r ∈ ℓ)
    (hσ : ∀ t, σ t ≠ t → r.New mem (σ t)) :
    Right P G role render F g ((⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs), ℓ) ns := by
  have hstep : After P (⟨.function f₁ p₁ w, b₁⟩, o) (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩, o.with σ c cs) := .more .here (.reuses hc h)
  refine ⟨.reuses hz.told hc h, layered_map σ true b₁ hz.layered, whole_map hF (fun t ht => ?_) hz.whole, fun {k f} hl hf => ?_, fun r' hr' t ht => ?_, fun t ht => ?_, fun h' t ht => hz.there h' t ht,
    fun fp hfp hf => ?_, fun r' hr' => ?_⟩
  · by_cases hs : σ t = t
    · rw [hs]; exact ht
    · exact hz.there f₁ _ (h.old t hs)
  · have hl' : LayerAt k f (⟨.function f₁ p₁ w, b₁⟩ : Conf (Tree.form M)) := by
      rcases hl with ⟨q, u, hq, hk⟩ | hl
      · cases hq; exact .inl ⟨p₁, w, rfl, by simpa using hk⟩
      · exact .inr (waits_map hl)
    obtain ⟨κ, here, sites, n, p, hst⟩ := hz.stands hl' hf
    obtain ⟨p', hst', _⟩ := stands_replaces hF hr₁ hc h hst
    exact ⟨κ, here, sites, n, p', hst'⟩
  · exact settled_replaces hF hr₁ hc h (hz.log r' hr' t ht)
  · rcases ht with ht | ⟨t', ht', rfl⟩
    · exact hz.kept t ht
    · exact ⟨r, hr, hσ t' ht'⟩
  · have hcount : fns (⟨.function f₁ (p₁.map (mem.onValue σ)) w, b₁.map (·.on mem σ)⟩ : Conf (Tree.form M)) =
        (fns (⟨.function f₁ p₁ w, b₁⟩ : Conf (Tree.form M))).map fun fp => (fp.1, fp.2.map (mem.onValue σ)) := by
      show (f₁, p₁.map (mem.onValue σ)) :: layerFns (b₁.map (·.on mem σ)) = _
      rw [map_fns]; rfl
    rw [hcount] at hfp
    obtain ⟨fp, hfp', rfl⟩ := List.mem_map.1 hfp
    exact (hz.plain fp hfp' hf).map _
  · obtain ⟨h₁, h₂, p, b, o', h₃, h₄⟩ := hz.runs r' hr'
    exact ⟨h₁, h₂, p, b, o', h₃, h₄.trans hstep⟩

end

end

end ReactCompiler.Blocks
