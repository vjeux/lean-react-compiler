import ReactCompiler.Blocks.Ends
import ReactCompiler.Blocks.Lift

/-!
# The renders that are running

`Stands` says how one of them stands: at its place, or waiting for its instruction. After each step it still stands like that, or it has ended (`stands_writes`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

section
variable (P) (G : M.Fn → Guide) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Prop) (F : Footing mem)

/-- A render `n` of `f`, with `k` layers below it, is at `p`, or its instruction there is running. -/
inductive Stands (κ : Marks mem) (here : Site) (sites : List Site) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (k : Nat) :
    State (F := Tree.form M) mem → List (Note mem (Tree.form M)) → Prop where
  | top {w b o ns} (h : TopAt P G role render κ here sites n f p w (⟨.function f p w, b⟩, o)) (hk : b.length = k) : Stands κ here sites n f p k (⟨.function f p w, b⟩, o) (n :: ns)
  | works {op vs w₀ y above b x ns} (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) (hi : Inner role render n f p w₀ ns x.1.now above x.2) (hk : b.length = k) :
      Stands κ here sites n f p k x ns

end

/-- A region is over: no code of it is left. Objects of regions 0 and 1 are never changed. -/
def Over' (here : Site) (sites : List Site) (p : At M) (b : Nat) : Prop := b ∉ placeRegions here sites p ∨ b = 0 ∨ b = 1

theorem _root_.ReactCompiler.Rules.After.trans {x y z : State (F := Tree.form M) mem} (h : After P x y) (h' : After P y z) : After P x z := by
  induction h' with
  | here => exact h
  | more _ hs ih => exact ih.more hs

theorem Over'.less {here here' : Site} {sites sites' : List Site} {p p' : At M} {b : Nat} (h : Over' here sites p b)
    (hs : ∀ c ∈ placeRegions here' sites' p', c ∈ placeRegions here sites p) : Over' here' sites' p' b := h.imp_left fun h hm => h (hs b hm)

section
variable {G : M.Fn → Guide} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Prop} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render g)
  (hcheck : ∀ f, render f → check (role f) (G f) (P f) = true)
include hF K hcheck

omit hF K in
theorem check_holds {f : M.Fn} (hf : render f) : stmtsFlat (P f).body = true ∧ (blockIds (P f)).Nodup ∧ (∀ x ∈ (P f).context ++ (P f).params.map (·.place), (G f).home x.decl = none) ∧
    (∀ b ∈ regionIds (P f), b ∈ (G f).holds 1) ∧ stmtsOK (G f) (role f) (blockIds (P f)) (regionIds (P f)) {} [] [] (P f).body = true := by
  have := hcheck f hf
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, within_iff, Option.isNone_iff_eq_none] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

omit K hcheck in
/-- A turn of a render that runs no instruction. -/
theorem top_goes {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p p' : At M} {w : M.World} {b : List (Layer (Tree.form M))} {o : Past mem}
    (h : TopAt P G role render κ here sites n f p w (⟨.function f p w, b⟩, o)) (hp : turn p = .goes p')
    (ha : After P (⟨.function f p w, b⟩, o) (⟨.function f p' w, b⟩, o)) :
    ∃ here' sites', TopAt P G role render κ here' sites' n f p' w (⟨.function f p' w, b⟩, o) ∧ ∀ c ∈ placeRegions here' sites' p', c ∈ placeRegions here sites p := by
  have build {here' : Site} {sites' : List Site} (hs : Seen P G role f κ w here' sites' p') (hc : Code P f p') (hr : ∀ c ∈ placeRegions here' sites' p', c ∈ placeRegions here sites p) :
      ∃ here' sites', TopAt P G role render κ here' sites' n f p' w (⟨.function f p' w, b⟩, o) ∧ ∀ c ∈ placeRegions here' sites' p', c ∈ placeRegions here sites p :=
    ⟨here', sites', ⟨h.fn, h.now, hs, hc, h.heap, h.own, fun ho hk => Fixed.later (h.fixed ho hk) ha, h.made, h.mine, h.whole, fun c hc => h.regions c (hr c hc)⟩, hr⟩
  cases p with
  | ends | stops => cases hp
  | inside now around v =>
    by_cases hb : ∃ s body rest, now = .stmts (.scope s body :: rest)
    · obtain ⟨s, body, rest, rfl⟩ := hb
      cases hp
      obtain ⟨hblock, later, reads, hl, hid, hr, hscope, hbody, haround⟩ := begin_ok h.seen
      have hfl : ((stmtsBlocks body).isEmpty = true ∧ stmtsFlat body = true) ∧ stmtsFlat rest = true := by
        have := h.code.2.1
        simpa only [nowFlat, stmtsFlat, stmtFlat, Bool.and_eq_true] using this
      have hnil : stmtsBlocks body = [] := List.isEmpty_iff.1 hfl.1.1
      have hcode : Code P f (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) := by
        refine ⟨List.Sublist.trans ?_ h.code.1, hfl.1.2, framesFlat_cons.2 ⟨rfl, framesFlat_cons.2 ⟨hfl.2, h.code.2.2⟩⟩⟩
        simp only [blocksAt, codeBlocks, nowBlocks, framesBlocks, frameBlocks, stmtsBlocks, stmtBlocks, hnil, List.nil_append, List.cons_append]
        exact List.sublist_cons_self _ _
      refine build (here' := { region := s.id, block := true, open_ := later }) (sites' := here :: here :: sites)
        ⟨⟨⟨_, _, fun _ h => h, fun _ h => h, by rw [stmtsOK_any _ [] _ [] body hnil]; exact hbody⟩, haround⟩, h.seen.2.1, fun _ _ e => by cases e⟩ hcode fun c hc => ?_
      simp only [placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.nil_append, List.cons_append, List.mem_cons, List.mem_append] at hc ⊢
      rcases hc with hc | hc | hc | hc | hc | hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl (.inl hc)))
      · exact .inl hc
      · exact .inl hc
      · exact .inr (.inr (.inl (.inr hc)))
      · exact .inr (.inr (.inr hc))
    · have hb' : ∀ s body rest, now ≠ .stmts (.scope s body :: rest) := fun s body rest e => hb ⟨s, body, rest, e⟩
      obtain ⟨here', sites', hs, _, hr⟩ := turn_ok (reached_allows hF κ w) h.seen h.code.2.1 hp hb'
      exact build hs (h.code.turn hp fun s body rest around' v' e => by cases e; exact hb' s body rest rfl).1 hr

/-- While an instruction of a render runs, what a region has made that is over stays as it is. -/
theorem work_settled {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ : M.World}
    {y : State (F := Tree.form M) mem} {above b : List (Layer (Tree.form M))} {x : State (F := Tree.form M) mem} (hf : render f)
    (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : Over' here sites p i) (hl : i ∉ (G f).lent) :
    mem.cell (x.1.world mem) t = mem.cell w₀ t :=
  (marked_settled hF h.top h.runs h.went (check_holds hcheck hf).2.2.2.1 hi ho hl).1

/-- What a region has made that is over is not changed by the next step. -/
theorem stands_same {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) {κ : Marks mem} {here : Site} {sites : List Site}
    {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {k : Nat} (hf : render f) (h : Stands P G role render F κ here sites n f p k x ns) {c : Conf (Tree.form M)} (hs : Writes P x.1 c)
    {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : Over' here sites p i) (hl : i ∉ (G f).lent) : mem.cell (c.world mem) t = mem.cell (x.1.world mem) t := by
  cases h with
  | @top w b o ns h hb =>
    cases writes_moves hs with
    | goes => rfl
    | @runs _ _ op vs _ _ hp =>
      show mem.cell (mem.world (M.start op vs w)) t = _
      rw [hF.world_start]; rfl
    | @returns _ _ e _ _ _ hp hb' => exact K.ended hT hf hp t (h.own hi) _ .here c hs
  | works h hin hb =>
    exact ((marked_settled hF h.top h.runs (work_went hF K hT hf h hin hs) (check_holds hcheck hf).2.2.2.1 hi ho hl).1).trans (work_settled hF K hcheck hf h hi ho hl).symm

/-- After a step of the run a render that was running still is, and what its regions have made that are over is as it was, or it has ended and nobody changes what it has made. -/
theorem stands_writes {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) (hlay : Layered (isFunction x.1.now) x.1.below)
    (hw : WholeConf F x.1) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {k : Nat} (hf : render f)
    (h : Stands P G role render F κ here sites n f p k x ns) {c : Conf (Tree.form M)} (hs : Writes P x.1 c) (hk : x.2.Leaves x.1 c) :
    (∃ κ' here' sites' n' p', Stands P G role render F κ' here' sites' n' f p' k (c, x.2.after P x.1) (notes P (roleAt role) x (c, x.2.after P x.1) ns) ∧
      ∀ t i, κ t = some i → Over' here sites p i → i ∉ (G f).lent → mem.cell (c.world mem) t = mem.cell (x.1.world mem) t ∧
        (κ' t = some i ∧ Over' here' sites' p' i ∨ Fixed P (c, x.2.after P x.1) t)) ∨
    c.below.length < k ∧ ∀ t i, κ t = some i → mem.cell (c.world mem) t = mem.cell (x.1.world mem) t ∧ Fixed P (c, x.2.after P x.1) t := by
  have hstep : After P x (c, x.2.after P x.1) := .more .here (.writes hs hk)
  have hG := (check_holds hcheck hf).2.2.2.1
  cases h with
  | @top w b o ns h hb =>
    cases writes_moves hs with
    | @goes _ _ p' _ _ hp =>
      have hturn : (Tree.form M).turn (P f) p = .goes p' := hp
      have hafter : o.after P ⟨.function f p w, b⟩ = o := by simp only [Past.after, hturn]
      have hnotes : notes P (roleAt role) (⟨.function f p w, b⟩, o) (⟨.function f p' w, b⟩, o.after P ⟨.function f p w, b⟩) (n :: ns) = n :: ns := by simp only [notes, hturn]
      simp only at hstep ⊢
      rw [hafter] at hstep hnotes ⊢
      rw [hnotes]
      obtain ⟨here', sites', h', hr⟩ := top_goes hF h hp hstep
      exact .inl ⟨κ, here', sites', n, p', .top h' hb, fun t i hi ho _ => ⟨rfl, .inl ⟨hi, ho.less hr⟩⟩⟩
    | @runs _ _ op vs _ _ hp =>
      have hturn : (Tree.form M).turn (P f) p = .runs op vs := hp
      have hafter : o.after P ⟨.function f p w, b⟩ = o := by simp only [Past.after, hturn]
      have hnotes : notes P (roleAt role) (⟨.function f p w, b⟩, o) (⟨.instr (M.start op vs w), .function f p :: b⟩, o.after P ⟨.function f p w, b⟩) (n :: ns) =
          { n with now := some (p, vs, (⟨.function f p w, b⟩, o)) } :: ns := by simp only [notes, hturn]
      simp only at hstep ⊢
      rw [hafter] at hstep hnotes ⊢
      rw [hnotes]
      have hwork := work_begins hF h hp (fun hr t ho hreach => K.given (n := n) hT hf hp hr t ho hreach) hstep rfl
      refine .inl ⟨κ, here, sites, _, p, .works hwork ⟨⟨[], ns, rfl, rfl⟩, ⟨[], o.calls, rfl, rfl, fun _ h => by cases h⟩, fun _ _ h => by cases h⟩ hb, fun t i hi ho _ => ⟨?_, .inl ⟨hi, ho⟩⟩⟩
      show mem.cell (mem.world (M.start op vs w)) t = _
      rw [hF.world_start]; rfl
    | @returns _ _ e _ _ _ hp hb' =>
      refine .inr ⟨?_, fun t i hi => ?_⟩
      · cases b with
        | nil => cases hb'
        | cons l b => cases l <;> cases hb' <;> (simp only [List.length_cons] at hb; show b.length < k; omega)
      · have hfix := K.ended hT hf hp t (h.own hi)
        have hcell : mem.cell (c.world mem) t = mem.cell w t := hfix _ .here c hs
        exact ⟨hcell, Fixed.later hfix hstep⟩
  | @works op vs w₀ y above b _ _ h hi hb =>
    have hsettled := fun {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : Over' here sites p i) (hl : i ∉ (G f).lent) => work_settled hF K hcheck hf h hi ho hl
    rcases work_goes hF K hT hf h hi hlay hs hk with ⟨above', h', hi'⟩ | ⟨rfl, g', e, w', hnow, hg', rfl, hE⟩
    · refine .inl ⟨κ, here, sites, n, p, .works h' hi' hb, fun t i hi ho hl => ⟨?_, .inl ⟨hi, ho⟩⟩⟩
      exact (work_settled hF K hcheck hf h' hi ho hl).trans (hsettled hi ho hl).symm
    · -- the instruction has ended
      obtain ⟨⟨now, below⟩, o⟩ := x
      have hconf := h.conf
      simp only at hconf hnow
      subst hconf hnow
      obtain ⟨a, r, hns, hlen⟩ := hi.notes
      have ha : a = [] := List.length_eq_zero_iff.1 hlen
      subst ha
      subst hns
      obtain ⟨b₀, hy⟩ := h.start
      have hyw : y.1.world mem = w₀ := by rw [hy]; rfl
      have hnotes : notes P (roleAt role) (⟨.instr g', [] ++ .function f p :: b⟩, o) (⟨.function f (after p e) w', b⟩, o.after P ⟨.instr g', [] ++ .function f p :: b⟩) ([] ++ n :: r) =
          n.done (roleAt role) (⟨.function f (after p e) w', b⟩, o.after P ⟨.instr g', [] ++ .function f p :: b⟩) :: r := by simp only [notes, hg', List.nil_append]
      have hfn : n.fn = f := h.top.fn
      have hworks : (roleAt role f p).isHook = false → Works mem P (roleAt role) render g (⟨.instr g', [] ++ .function f p :: b⟩, o) (n :: r) n p vs y := fun hh =>
        ⟨hT, List.mem_cons_self, by rw [hfn]; exact hf, h.now, by rw [hfn]; exact hh⟩
      have hwhole : mem.Whole w' ∧ Only mem.onValue (mem.Has w') e.val := by
        cases hw with
        | instr _ hu _ => exact hF.ends_whole hu hg'
      have hafter : After P y (⟨.function f (after p e) w', b⟩, o.after P ⟨.instr g', [] ++ .function f p :: b⟩) := h.after.trans hstep
      obtain ⟨here', sites', htop, _, hr⟩ := marked_top hF h.top h.runs hE hG h.now hyw (x' := (⟨.function f (after p e) w', b⟩, o.after P ⟨.instr g', [] ++ .function f p :: b⟩)) rfl
        hwhole.1 hwhole.2 (fun hh => (K.rest (hworks hh) rfl hg').trans (by rw [hyw]))
        (fun hr v he => by
          have := K.reads (hworks (by rw [hr]; rfl)) (by rw [hfn]; exact hr) rfl (he ▸ hg')
          rw [hyw] at this; exact this)
        (fun hr t ht => K.elements (hworks (by rcases hr with hr | hr <;> rw [hr] <;> rfl)) (by rw [hfn]; exact hr) rfl hg' hs t (by rw [hyw]; exact ht)) hafter
      simp only
      rw [hnotes]
      refine .inl ⟨_, here', sites', _, after p e, .top htop hb, fun t i hi ho hl => ?_⟩
      obtain ⟨h₁, h₂⟩ := marked_settled hF h.top h.runs hE.toWent hG hi ho hl
      exact ⟨h₁.trans (hsettled hi ho hl).symm, h₂.imp (fun h => ⟨h, ho.less hr⟩) fun h => Fixed.later h hafter⟩

end

end ReactCompiler.Blocks
