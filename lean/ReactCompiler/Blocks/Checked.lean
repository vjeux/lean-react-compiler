import ReactCompiler.Blocks.Captures
import ReactCompiler.Blocks.Within

/-!
# What the check accepts is fine

`check_sound`: when `check` accepts each component and each hook of a program, and the program keeps the Rules of React, then its blocks are fine (`Fine`). With `safe` it follows that the
program may remember its blocks (`check_safe`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}


theorem after_has (hF : F.Lawful) {x y : State (F := Tree.form M) mem} (h : After P x y) {t : mem.Ref} (ht : mem.Has (x.1.world mem) t) : mem.Has (y.1.world mem) t := by
  induction h with
  | here => exact ht
  | more _ hs ih => cases hs with
    | writes h _ => exact writes_has hF h ih
    | @reuses f p w w' below o call calls σ hc h =>
      show mem.cell w' t ≠ none
      have ih : mem.cell w t ≠ none := ih
      by_cases hσ : σ t = t
      · rw [h.others t hσ]
        cases hx : mem.cell w t with
        | none => exact absurd hx ih
        | some => exact nofun
      · rw [h.replaced t hσ]; exact ih

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render R g)
  (hcheck : ∀ f, render f → Passes (role f) (G f) (P f)) (hplain : ∀ f, ¬render f → stmtsBlocks (P f).body = [])
include hF K hcheck hplain

omit hF K hcheck hplain in
/-- Only a render can be at the beginning of a block. -/
theorem begins_render {f : M.Fn} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {vars : Vars M} {w : M.World}
    {below : List (Layer (Tree.form M))} {o : Past mem} {ℓ : List (Ran M)} {ns : List (Note mem (Tree.form M))}
    (h : Right P G role render F g ((begins f s body rest around vars w below, o), ℓ) ns) : render f := Classical.byContradiction fun hf => by
  have := (h.plain (f, _) List.mem_cons_self hf).1
  cases this

/-- A block that runs as a whole. -/
theorem right_block {f : M.Fn} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {vars vars' : Vars M} {w w' : M.World}
    {below : List (Layer (Tree.form M))} {o o' : Past mem} {ℓ : List (Ran M)} {ns : List (Note mem (Tree.form M))}
    (h : Right P G role render F g ((begins f s body rest around vars w below, o), ℓ) ns) {n : Nat} (hr : Steps P n (bodyStart f body vars w) (bodyEnd f vars' w'))
    (hg : Goes mem P (n + 1) (begins f s body rest around vars w below, o) (ends f s rest around vars' w' below, o')) (u : M.World) :
    ∃ ns', Right P G role render F g ((ends f s rest around vars' w' below, o'), ℓ) ns' ∧
      Right P G role render F g ((ends f s rest around vars' w' below, o'), ℓ ++ [⟨f, s, body, u, vars, w, vars', w'⟩]) ns' ∧
      (∀ t, mem.New w w' t → Settled P G role render F (ends f s rest around vars' w' below, o') ns' t) ∧ mem.rest w' = mem.rest w ∧
      ∀ t, Settled P G role render F (begins f s body rest around vars w below, o) ns t → Settled P G role render F (ends f s rest around vars' w' below, o') ns' t ∧
        mem.cell w' t = mem.cell w t := by
  have hf := begins_render h
  obtain ⟨κ₀, here₀, sites₀, n₀, σ, htop, hσ, hopens, x', ns', hg', hx⟩ := block_runs hF K hcheck hplain hf h hr (alive_end _ _ _)
  cases goes_one hg hg'
  obtain ⟨hnew, hrest⟩ := block_ends hcheck hf hopens hσ hx
  refine ⟨ns', hx.right, ⟨hx.right.told, hx.right.layered, hx.right.whole, hx.right.stands, fun r hr => ?_, fun t ht => ?_, hx.right.there, hx.right.plain, fun r hr => ?_⟩, hnew, hrest,
    fun _ ht => hx.settled ht⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact hx.right.log r hr
    · cases List.mem_singleton.1 hr; exact hnew
  · obtain ⟨r, hr, ht⟩ := hx.right.kept t ht
    exact ⟨r, List.mem_append_left _ hr, ht⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact hx.right.runs r hr
    · cases List.mem_singleton.1 hr
      refine ⟨hf, fun x hx => ?_, _, _, _, h.told.after, hx.after⟩
      cases hv : vars x with
      | none => exact hv
      | some a =>
        have hmem : (s, body) ∈ blocksAt (.inside (.stmts (.scope s body :: rest)) around vars) := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
        exact absurd rfl ((htop.seen.2.1 x a hv).2 s.id hx _ hmem)

/-- What holds of a run goes on, also when what a block has made is replaced. -/
theorem right_move {z z' : Track mem} {ns : List (Note mem (Tree.form M))} (h : Right P G role render F g z ns) (hm : Move P z z') :
    ∃ ns', Right P G role render F g z' ns' ∧
      ∀ t, Settled P G role render F z.1 ns t → Settled P G role render F z'.1 ns' t ∧ mem.cell z'.world t = mem.cell z.world t := by
  cases hm with
  | step hs =>
    have hk := right_leaves hF K hcheck h (.inl hs)
    exact ⟨_, right_writes hF K hcheck hplain h (.inl hs), fun t ht => ⟨settled_next hF K hcheck h.told h.layered h.whole ht (.inl hs) hk, settled_writes hF K hcheck h.told h.whole ht (.inl hs)⟩⟩
  | @gets c o ℓ c' g' k x hs hx =>
    have hw : Writes P c c' := .inr ⟨g', k, x, hs, hx⟩
    have hk := right_leaves hF K hcheck h hw
    have hr := right_writes hF K hcheck hplain h hw
    have hsettled := fun t ht => settled_next hF K hcheck h.told h.layered h.whole (t := t) ht hw hk
    have hafter : o.after P c = o := by
      obtain ⟨hnow, l, hl, _⟩ := needs_now hs
      obtain ⟨now, b⟩ := c
      simp only at hnow; subst hnow
      simp only [Past.after, hl]
    simp only [hafter] at hr hsettled
    exact ⟨_, hr, fun t ht => ⟨hsettled t ht, settled_writes hF K hcheck h.told h.whole ht hw⟩⟩
  | @block f s body rest around vars w below o ℓ c cs n vars' w' o' hc hr ho =>
    obtain ⟨ns', _, h', _, _, hs⟩ := right_block hF K hcheck hplain h hr ho c.began
    exact ⟨ns', h', hs⟩
  | @replaced f s body rest around vars w below o ℓ c cs n vars' w' o' σ r hc hr ho hrep hl _ _ hσ =>
    obtain ⟨ns', h', _, _, _, hs⟩ := right_block hF K hcheck hplain h hr ho w
    have hf := begins_render h
    exact ⟨ns', right_replaces hF hf hc hrep h' hl fun t ht => (hσ t ht).2, fun t ht => ⟨settled_replaces hF hf hc hrep (hs t ht).1, (hs t ht).2⟩⟩

theorem right_later {z z' : Track mem} {ns : List (Note mem (Tree.form M))} (h : Right P G role render F g z ns) (hl : Later P z z') :
    ∃ ns', Right P G role render F g z' ns' ∧
      ∀ t, Settled P G role render F z.1 ns t → Settled P G role render F z'.1 ns' t ∧ mem.cell z'.world t = mem.cell z.world t := by
  induction hl with
  | here => exact ⟨ns, h, fun _ ht => ⟨ht, rfl⟩⟩
  | more _ hm ih =>
    obtain ⟨ns', h', hs⟩ := ih
    obtain ⟨ns'', h'', hs'⟩ := right_move hF K hcheck hplain h' hm
    exact ⟨ns'', h'', fun t ht => ⟨(hs' t (hs t ht).1).1, (hs' t (hs t ht).1).2.trans (hs t ht).2⟩⟩

/-- Nobody changes an object that is settled. -/
theorem settled_steady {z : Track mem} {ns : List (Note mem (Tree.form M))} (h : Right P G role render F g z ns) {t : mem.Ref} (ht : Settled P G role render F z.1 ns t) : Steady P z t :=
  fun _ hl => by
    obtain ⟨_, _, hs⟩ := right_later hF K hcheck hplain h hl
    exact (hs t ht).2

/-- An instruction that runs in a block of a render. What it can get to is of the block, or of a region that was over when the block began, or belongs to none. -/
theorem block_instr {f : M.Fn} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {vars : Vars M} {w : M.World}
    {below : List (Layer (Tree.form M))} {o : Past mem} {ℓ : List (Ran M)} {ns₀ : List (Note mem (Tree.form M))}
    (h : Right P G role render F g ((begins f s body rest around vars w below, o), ℓ) ns₀) {n : Nat} {c : Conf (Tree.form M)} (hs : Steps P n (bodyStart f body vars w) c) {g' : M.Going}
    (hc : c.now = .instr g') :
    ∃ (κ₀ : Marks mem) (n₀ : Note mem (Tree.form M)), (∀ {t}, n₀.own t → κ₀ t = none → Fixed P (begins f s body rest around vars w below, o) t) ∧ After P n₀.since (begins f s body rest around vars w below, o) ∧
      ∃ (x : State (F := Tree.form M) mem) (ns : List (Note mem (Tree.form M))) (κ : Marks mem) (m : Note mem (Tree.form M)) (p : At M) (vs : List M.Value) (w₀ : M.World)
        (y : State (F := Tree.form M) mem), x.1.now = .instr g' ∧ c.world mem = mem.world g' ∧ Works mem P (roleAt role) render g x ns m p vs y ∧ y.1.world mem = w₀ ∧ m.since = n₀.since ∧
        (∀ {t}, mem.Has w t → mem.Has w₀ t) ∧ (∀ {t}, mem.Has w t → m.own t → n₀.own t) ∧ (∀ {t}, m.own t → mem.Has w₀ t) ∧ (∀ {t}, mem.Has w₀ t → mem.Has (mem.world g') t) ∧
        F.holds (with_ mem (Given κ w₀ vs) w₀ (mem.world g')) g' ∧ mem.Closed (with_ mem (Given κ w₀ vs) w₀ (mem.world g')) (mem.world g') ∧
        ∀ {t}, mem.Has w t → Given κ w₀ vs t → κ₀ t ≠ none → Settled P G role render F (begins f s body rest around vars w below, o) ns₀ t := by
  have hf := begins_render h
  have ha : Alive c := by
    rintro f' p u rfl; cases hc
  obtain ⟨κ₀, here₀, sites₀, n₀, σ, htop, hσ, hopens, x, ns, hg, hx⟩ := block_runs hF K hcheck hplain hf h hs ha
  have hnow : x.1.now = .instr g' := by
    have := hx.plugged
    obtain ⟨d, o'⟩ := x
    cases this with
    | self => cases hc
    | above => exact hc
  have hworld : c.world mem = mem.world g' := by
    obtain ⟨now, b⟩ := c
    simp only at hc; subst hc; rfl
  have hxw : x.1.world mem = mem.world g' := hx.plugged.world.trans hworld
  obtain ⟨κ, here, sites, m, p, hst, hw⟩ := hx.stands
  refine ⟨κ₀, n₀, htop.fixed, htop.since, x, ns, κ, m, p, ?_⟩
  have hst' := hst
  cases hst with
  | top => cases hnow
  | @works op vs w₀ y above b _ _ h hi hk =>
    obtain ⟨b₀, hy⟩ := h.start
    have hyw : y.1.world mem = w₀ := by rw [hy]; rfl
    have hlast : m.last x = w₀ := by simp only [Note.last, h.now]; exact hyw
    rw [hlast] at hw
    obtain ⟨now, pre, v, hp, hfree⟩ := plugged_place hx.plugged hst'
    have hsite : here = σ := by
      subst hp; exact within_site hσ (stands_site hst') hfree.2.1 hw.sites hopens.old
    subst hsite
    have hG := (check_holds hcheck hf).2.2.2.1
    have hfn : m.fn = f := h.top.fn
    obtain ⟨a, r, hns, _⟩ := hi.notes
    obtain ⟨args, k, targets, around', v', hp', hread⟩ := runs_place h.runs
    have hact : (roleAt role f p).isHook = false ∧ ∀ {t i}, Reach mem w₀ vs t → κ t = some i → (i = here.region ∨ i = 0 ∨ i = 1 ∨ i ∉ here.open_) ∧ i ∉ (G f).lent := by
      subst hp'
      obtain ⟨hhook, hreach⟩ := block_action hopens.block (show actionOK (G f) (role f) here (.op op args k targets) = true from h.top.seen.1.1.1)
      obtain ⟨_, hrs, _⟩ := operands h.top hread hG
      exact ⟨hhook, fun ht hi => hreach _ (hrs _ ht _ hi)⟩
    have hholds := h.holds
    have hclosed := h.stays.closed
    have hhas := h.has
    rw [hnow] at hholds
    rw [hxw] at hholds hclosed hhas
    refine ⟨vs, w₀, y, hnow, hworld, ⟨hx.right.told, by rw [hns]; exact List.mem_append_right _ List.mem_cons_self, by rw [hfn]; exact hf, h.now, by rw [hfn]; exact hact.1⟩, hyw, hw.since,
      hw.has, hw.own, h.top.mine, fun ht => hhas _ ht, hholds, hclosed, fun {t} ht hgiven hk => ?_⟩
    rcases hw.marks ht with hm | hm
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hk
      have hκ : κ t = some i := hm.trans hi
      have := hact.2 (hgiven.resolve_left (by rw [hκ]; exact nofun)) hκ
      exact hopens.over hi this.1 this.2
    · exact hm.2

/-- A program whose guides agree with its renders is fine. -/
theorem agrees_sound (hwhole : F.whole g) : Fine P F g := by
  have hright {z : Track mem} (hl : Later P ((⟨.instr g, []⟩, .none mem), []) z) : ∃ ns, Right P G role render F g z ns := by
    obtain ⟨ns, h, _⟩ := right_later hF K hcheck hplain (right_start hwhole) hl
    exact ⟨ns, h⟩
  refine ⟨fun {f s body rest around vars w below o ℓ n c g'} hl hs hc => ?_, fun hl hs hc hcall => ?_, fun hl hs hc hn => ?_, fun {f s body rest around vars w below o ℓ c cs n vars' w' o'} hl hc hs hg => ?_,
    fun {f s body rest around vars w below o ℓ c cs r} hl hc hr hrf hrs hdeps => ?_, fun {f s body rest around vars w below o ℓ} hl => ?_⟩
  · obtain ⟨ns₀, h⟩ := hright hl
    obtain ⟨κ₀, n₀, hfixed, hsince, x, ns, κ, m, p, vs, w₀, y, hnow, hworld, hworks, hyw, hm, hhas, hown, hmine, hhas', hholds, hclosed, hgiven⟩ := block_instr hF K hcheck hplain h hs hc
    have hsteady := fun {t : mem.Ref} (ht : Settled P G role render F (begins f s body rest around vars w below, o) ns₀ t) => settled_steady hF K hcheck hplain h ht
    have hsees := hF.sees_holds (K .looks hworks hnow) hholds hclosed
    have hxw : x.1.world mem = mem.world g' := by
      obtain ⟨⟨now, b⟩, o'⟩ := x
      simp only at hnow; subst hnow; rfl
    rw [hworld]
    refine hF.sees_more (fun t ht => ?_) hsees
    obtain ⟨hv, hg⟩ := ht
    rw [hm, hyw, hxw] at hv
    by_cases hw : mem.Has w t
    · refine .inl ⟨hw, ?_⟩
      have hg : Given κ w₀ vs t := hg.resolve_right fun h => h.1 (hhas hw)
      rcases hv with hv | hv | hv
      · exact hsteady (.inl (Fixed.later hv.2.2 hsince))
      · cases hk : κ₀ t with
        | none => exact hsteady (.inl (hfixed (hown hw hv) hk))
        | some => exact hsteady (hgiven hw hg (by rw [hk]; exact nofun))
      · exact absurd (hhas hw) hv.1
    · refine .inr ⟨hw, ?_⟩
      rcases hv with hv | hv | hv
      · exact absurd (after_has hF hsince hv.1) hw
      · exact hhas' (hmine hv)
      · exact hv.2
  · obtain ⟨ns₀, h⟩ := hright hl
    obtain ⟨κ₀, n₀, _, _, x, ns, κ, m, p, vs, w₀, y, hnow, _, hworks, _⟩ := block_instr hF K hcheck hplain h hs hc
    exact hplain _ (K .alone hworks hnow hcall)
  · obtain ⟨ns₀, h⟩ := hright hl
    obtain ⟨κ₀, n₀, _, _, x, ns, κ, m, p, vs, w₀, y, hnow, _, hworks, _⟩ := block_instr hF K hcheck hplain h hs hc
    exact K .asks hworks hnow hn
  · obtain ⟨ns₀, h⟩ := hright hl
    obtain ⟨ns', _, h', hnew, hrest, _⟩ := right_block hF K hcheck hplain h hs hg c.began
    exact ⟨fun t ht => settled_steady hF K hcheck hplain h' (hnew t ht), hrest⟩
  · obtain ⟨ns₀, h⟩ := hright hl
    have hf := begins_render h
    subst hrf hrs
    obtain ⟨_, hnone, p, b, o', hstart, hthen⟩ := h.runs r hr
    obtain ⟨κ₀, here₀, sites₀, n₀, p₀, hst⟩ := h.stands (.inl ⟨_, _, rfl, rfl⟩) hf
    refine ⟨fun x hx => ?_, K .meets hstart hthen hf⟩
    cases hst with
    | works hw _ hk =>
      exfalso
      have := congrArg List.length (show below = _ ++ _ :: _ from hw.conf)
      simp only [List.length_append, List.length_cons] at this
      have hk : _ = below.length := hk
      omega
    | top htop =>
      obtain ⟨_, _, _, _, _, _, hscope, _, _⟩ := begin_ok htop.seen
      simp only [scopeOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hscope
      rcases hscope.2 x hx with hd | hh
      · exact hdeps x hd
      · rw [hnone x hh]
        cases hv : vars x with
        | none => rfl
        | some a =>
          have hmem : (r.scope, body) ∈ blocksAt (.inside (.stmts (.scope r.scope body :: rest)) around vars) := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
          exact absurd rfl ((htop.seen.2.1 x a hv).2 r.scope.id hh _ hmem)
  · obtain ⟨ns₀, h⟩ := hright hl
    have hf := begins_render h
    obtain ⟨κ₀, here₀, sites₀, n₀, p₀, hst⟩ := h.stands (.inl ⟨_, _, rfl, rfl⟩) hf
    cases hst with
    | works hw _ hk =>
      exfalso
      have := congrArg List.length (show below = _ ++ _ :: _ from hw.conf)
      simp only [List.length_append, List.length_cons] at this
      have hk : _ = below.length := hk
      omega
    | top htop =>
      obtain ⟨_, later, reads, _, _, hr, hscope, _, _⟩ := begin_ok htop.seen
      simp only [scopeOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.isEmpty_iff, decide_eq_true_eq] at hscope
      refine ⟨fun d hd => hscope.1.2 d hd, fun x hx hw => (hscope.1.1.2 x hw).resolve_left fun hn => hn ?_⟩
      have hx : x ∈ scopeReads s ++ (stmtsReads rest ++ framesReads around) := hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (hr x hx)

theorem agrees_safe {L : Likeness M} (hL : L.Lawful) (hS : L.Sweeps mem) (hnear : ∀ {m n u u' w w'}, L.world m u u' → L.world n w w' → (R.near u w ↔ R.near u' w')) (hwhole : F.whole g) :
    Safe mem L g P (remembering R P Eq) :=
  safe hL hF hS ⟨fun f => (Classical.em (render f)).elim (fun hf => (check_holds hcheck hf).1) fun hf => stmts_plain _ (hplain f hf),
    fun f => (Classical.em (render f)).elim (fun hf => (check_holds hcheck hf).2.1.1) fun hf => by rw [hplain f hf]; exact List.nodup_nil⟩
    (agrees_sound hF K hcheck hplain hwhole) (fun f ha => Classical.byContradiction fun hf => asks_blocks.1 ha (hplain f hf)) hnear ⟨K .called, K .order⟩ hwhole

end

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render R g)
  [DecidableEq M.Op] [DecidableEq M.Ask] (hcheck : ∀ f, render f → check (role f) (G f) (P f) = true) (hplain : ∀ f, ¬render f → stmtsBlocks (P f).body = [])
include hF K hcheck hplain

/-- spec 002 FR2: a program whose renders the check accepts, with any guides, and which keeps the Rules of React, is fine: each of its blocks can be skipped when the variables that it
depends on are the same. Functions that are no renders have no blocks. -/
theorem check_sound (hwhole : F.whole g) : Fine P F g := agrees_sound hF (K.captures (capturing_captures role G)) (fun f hf => check_passes (hcheck f hf)) hplain hwhole

/-- spec 001 FR2: what the check accepts is safe when it remembers its blocks, in any language whose objects keep to these laws, and whatever React does with the caches that it may do.
React takes worlds that are alike for the same. -/
theorem check_safe {L : Likeness M} (hL : L.Lawful) (hS : L.Sweeps mem) (hnear : ∀ {m n u u' w w'}, L.world m u u' → L.world n w w' → (R.near u w ↔ R.near u' w')) (hwhole : F.whole g) :
    Safe mem L g P (remembering R P Eq) := agrees_safe hF (K.captures (capturing_captures role G)) (fun f hf => check_passes (hcheck f hf)) hplain hL hS hnear hwhole

end

end ReactCompiler.Blocks
