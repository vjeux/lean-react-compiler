import ReactCompiler.Blocks.Layers
import ReactCompiler.Blocks.Lift

/-!
# What is above a render

While an instruction of a render runs, other functions can be called above it. What is remembered of the run has one note and one call for each function, in the same order (`Inner`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} {g : M.Going}

/-! ## The steps, one by one -/

/-- The ways in which a run goes on. -/
inductive Moves (P : Program (Tree.form M)) : Conf (Tree.form M) → Conf (Tree.form M) → Prop where
  | goes {f p p' w b} (h : turn p = .goes p') : Moves P ⟨.function f p w, b⟩ ⟨.function f p' w, b⟩
  | runs {f p op vs w b} (h : turn p = .runs op vs) : Moves P ⟨.function f p w, b⟩ ⟨.instr (M.start op vs w), .function f p :: b⟩
  | returns {f p e w b c} (h : turn p = .ends e) (hb : goesBack P e w b = .next c) : Moves P ⟨.function f p w, b⟩ c
  | next {g g' b} (h : M.step g = .next g') : Moves P ⟨.instr g, b⟩ ⟨.instr g', b⟩
  | gets {g g' k x b} (h : M.step g = .needs k) (hx : k x = some g') : Moves P ⟨.instr g, b⟩ ⟨.instr g', b⟩
  | calls {g f vs w b} (h : M.step g = .calls f vs w) : Moves P ⟨.instr g, b⟩ ⟨.function f ((Tree.form M).enter (P f) vs) w, .instr g :: b⟩
  | ends {g e w b c} (h : M.step g = .ends e w) (hb : goesBack P e w b = .next c) : Moves P ⟨.instr g, b⟩ c

theorem writes_moves {c c' : Conf (Tree.form M)} (h : Writes P c c') : Moves P c c' := by
  obtain ⟨now, b⟩ := c
  cases now with
  | function f p w =>
    cases hp : turn p with
    | goes q =>
      rcases h with h | ⟨g, k, x, h, _⟩
      · rw [step_goes hp] at h; cases h; exact .goes hp
      · rw [step_goes hp] at h; cases h
    | runs op vs =>
      rcases h with h | ⟨g, k, x, h, _⟩
      · rw [step_runs hp] at h; cases h; exact .runs hp
      · rw [step_runs hp] at h; cases h
    | ends e =>
      rcases h with h | ⟨g, k, x, h, _⟩
      · rw [step_ends hp] at h; exact .returns hp h
      · rw [step_ends hp] at h; unfold goesBack at h; split at h <;> cases h
    | stops =>
      rcases h with h | ⟨g, k, x, h, _⟩
      · rw [step_stops hp] at h; cases h
      · rw [step_stops hp] at h; cases h
  | instr g =>
    cases hg : M.step g with
    | next g' =>
      rcases h with h | ⟨_, k, x, h, _⟩ <;> simp only [step, hg] at h <;> cases h
      exact .next hg
    | needs k =>
      rcases h with h | ⟨_, k', x, h, hx⟩ <;> simp only [step, hg] at h <;> cases h
      obtain ⟨g'', hx', rfl⟩ := Option.map_eq_some_iff.1 hx
      exact .gets hg hx'
    | calls f vs w =>
      rcases h with h | ⟨_, k, x, h, _⟩ <;> simp only [step, hg] at h <;> cases h
      exact .calls hg
    | ends e w =>
      rcases h with h | ⟨_, k, x, h, _⟩ <;> simp only [step, hg] at h
      · exact .ends hg h
      · unfold goesBack at h; split at h <;> cases h
    | stops => rcases h with h | ⟨_, k, x, h, _⟩ <;> simp only [step, hg] at h <;> cases h

theorem layered_writes {now : Now (Tree.form M)} {b : List (Layer (Tree.form M))} (h : Layered (isFunction now) b) {c : Conf (Tree.form M)} (hs : Writes P ⟨now, b⟩ c) :
    Layered (isFunction c.now) c.below := by
  cases writes_moves hs with
  | goes | next | gets => exact h
  | runs | calls => exact h
  | returns _ hb =>
    cases b with
    | nil => cases hb
    | cons l b => cases l <;> cases hb <;> first | exact h | exact h.elim
  | ends _ hb =>
    cases b with
    | nil => cases hb
    | cons l b => cases l <;> cases hb <;> first | exact h | exact h.elim

/-! ## Notes and calls -/

/-- How many functions are running. -/
def count (now : Now (Tree.form M)) (above : List (Layer (Tree.form M))) : Nat := (fns ⟨now, above⟩).length

/-- While an instruction of the render `n` of `f` runs: the notes and the calls of the functions above it come first. All these calls have begun after the world `w₀`. If the instruction calls
no hook, none of these functions is a render. -/
structure Inner (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (w₀ : M.World) (ns : List (Note mem (Tree.form M)))
    (now : Now (Tree.form M)) (above : List (Layer (Tree.form M))) (o : Past mem) : Prop where
  notes : ∃ a b, ns = a ++ n :: b ∧ a.length = count now above
  calls : ∃ a b, o.calls = a ++ b ∧ a.length = count now above ∧ ∀ c ∈ a, ∀ t, mem.Has w₀ t → mem.Has c.began t
  alone : (roleAt role f p).isHook = false → ∀ fp ∈ fns ⟨now, above⟩, ¬render fp.1

theorem inner_goes (hF : F.Lawful) {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {w₀ : M.World} {ns : List (Note mem (Tree.form M))} {now : Now (Tree.form M)}
    {above b : List (Layer (Tree.form M))} {o : Past mem} (h : Inner role render n f p w₀ ns now above o) (hl : Layered (isFunction now) (above ++ .function f p :: b))
    (hw : ∀ t, mem.Has w₀ t → mem.Has ((⟨now, above⟩ : Conf (Tree.form M)).world mem) t) {c : Conf (Tree.form M)} (hs : Writes P ⟨now, above ++ .function f p :: b⟩ c)
    (ha : (roleAt role f p).isHook = false → ∀ g f' us u, now = .instr g → M.step g = .calls f' us u → ¬render f') {x' : State (F := Tree.form M) mem} :
    (∃ now' above', c = ⟨now', above' ++ .function f p :: b⟩ ∧
      Inner role render n f p w₀ (notes P (roleAt role) (⟨now, above ++ .function f p :: b⟩, o) x' ns) now' above' (o.after P ⟨now, above ++ .function f p :: b⟩)) ∨
    above = [] ∧ ∃ g e w', now = .instr g ∧ M.step g = .ends e w' ∧ c = ⟨.function f (after p e) w', b⟩ := by
  obtain ⟨⟨a, r, rfl, hn⟩, ⟨cs, cs', hc, hcn, hcw⟩, halone⟩ := h
  cases writes_moves hs with
  | @goes f' q q' w _ hq =>
    cases a with
    | nil => cases hn
    | cons m a =>
      refine .inl ⟨_, above, rfl, ⟨⟨m :: a, r, ?_, hn⟩, ⟨cs, cs', ?_, hcn, hcw⟩, fun hh fp hfp => ?_⟩⟩
      · simp only [notes, List.cons_append, show (Tree.form M).turn (P f') q = _ from hq]
      · simp only [Past.after, show (Tree.form M).turn (P f') q = _ from hq]; exact hc
      · rcases List.mem_cons.1 hfp with rfl | hfp
        · exact halone hh (f', q) List.mem_cons_self
        · exact halone hh fp (List.mem_cons_of_mem _ hfp)
  | @runs f' q op vs w _ hq =>
    cases a with
    | nil => cases hn
    | cons m a =>
      refine .inl ⟨_, .function f' q :: above, rfl, ⟨⟨{ m with now := some (q, vs, (⟨.function f' q w, above ++ .function f p :: b⟩, o)) } :: a, r, ?_, hn⟩, ⟨cs, cs', ?_, hcn, hcw⟩,
        halone⟩⟩
      · simp only [notes, List.cons_append, show (Tree.form M).turn (P f') q = _ from hq]
      · simp only [Past.after, show (Tree.form M).turn (P f') q = _ from hq]; exact hc
  | @returns f' q e w _ _ hq hb =>
    cases a with
    | nil => cases hn
    | cons m a => cases cs with
      | nil => cases hcn
      | cons c₁ cs =>
        cases above with
        | nil => exact hl.elim
        | cons l above => cases l with
          | function => exact hl.elim
          | instr g' =>
            cases hb
            refine .inl ⟨_, above, rfl, ⟨⟨a, r, ?_, Nat.succ.inj hn⟩, ⟨cs, cs', ?_, Nat.succ.inj hcn, fun c hc => hcw c (List.mem_cons_of_mem _ hc)⟩,
              fun hh fp hfp => halone hh fp (List.mem_cons_of_mem _ hfp)⟩⟩
            · simp only [notes, List.cons_append, show (Tree.form M).turn (P f') q = _ from hq]
            · simp only [Past.after, show (Tree.form M).turn (P f') q = _ from hq]; rw [hc]; rfl
  | @next g' g'' _ hg =>
    refine .inl ⟨_, above, rfl, ⟨⟨a, r, ?_, hn⟩, ⟨cs, cs', ?_, hcn, hcw⟩, halone⟩⟩
    · simp only [notes, hg]
    · simp only [Past.after, hg]; exact hc
  | @gets g' g'' k v _ hg hx =>
    refine .inl ⟨_, above, rfl, ⟨⟨a, r, ?_, hn⟩, ⟨cs, cs', ?_, hcn, hcw⟩, halone⟩⟩
    · simp only [notes, hg]
    · simp only [Past.after, hg]; exact hc
  | @calls g' f' vs w _ hg =>
    refine .inl ⟨_, .instr g' :: above, rfl, ⟨⟨⟨f', fun _ => False, x', none⟩ :: a, r, ?_, congrArg Nat.succ hn⟩,
      ⟨⟨w, fun _ => False⟩ :: cs, cs', ?_, congrArg Nat.succ hcn, fun c hc t ht => ?_⟩, fun hh fp hfp => ?_⟩⟩
    · simp only [notes, hg, List.cons_append]
    · simp only [Past.after, hg, hc, List.cons_append]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hF.step_has (by rw [hg]; rfl) (hw t ht)
      · exact hcw c hc t ht
    · rcases List.mem_cons.1 hfp with rfl | hfp
      · exact ha hh g' f' vs w rfl hg
      · exact halone hh fp hfp
  | @ends g' e w _ _ hg hb =>
    cases above with
    | nil => cases hb; exact .inr ⟨rfl, g', e, w, rfl, hg, rfl⟩
    | cons l above => cases l with
      | instr => exact hl.elim
      | function f' q =>
        cases hb
        cases a with
        | nil => cases hn
        | cons m a =>
          refine .inl ⟨_, above, rfl, ⟨⟨m.done (roleAt role) x' :: a, r, ?_, hn⟩, ⟨cs, cs', ?_, hcn, hcw⟩, fun hh fp hfp => ?_⟩⟩
          · simp only [notes, hg, List.cons_append]
          · simp only [Past.after, hg]; exact hc
          · rcases List.mem_cons.1 hfp with rfl | hfp
            · exact halone hh (f', q) List.mem_cons_self
            · exact halone hh fp (List.mem_cons_of_mem _ hfp)

/-- What is remembered as made by ended calls gets more when a call ends. -/
theorem after_made {c : Conf (Tree.form M)} {o : Past mem} {h : M.Fn} {r : mem.Ref} (hm : (o.after P c).made h r) : o.made h r ∨
    ∃ p u b e c₁ cs, c = ⟨.function h p u, b⟩ ∧ turn p = .ends e ∧ o.calls = c₁ :: cs ∧ ¬mem.Has c₁.began r ∧ mem.Has u r := by
  obtain ⟨now, b⟩ := c
  cases now with
  | instr g => simp only [Past.after] at hm; split at hm <;> exact .inl hm
  | function f p u =>
    simp only [Past.after] at hm
    split at hm
    · next e c cs hp hc =>
      rcases hm with hm | ⟨rfl, h₁, h₂⟩
      · exact .inl hm
      · exact .inr ⟨p, u, b, e, c, cs, rfl, hp, hc, fun h => h h₁, h₂⟩
    · exact .inl hm

/-! ## An instruction goes on -/

/-- "Side effects must run outside of render": a render changes only what it has made itself. Whoever changes an object looks at it, so this follows from the rule about that. -/
theorem _root_.ReactCompiler.Rules.Kept.changes (K : Kept (mem := mem) P (roleAt role) F render R g) (hF : F.Lawful) {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))}
    {n : Note mem (Tree.form M)} {p : At M} {vs : List M.Value} {y : State (F := Tree.form M) mem} (h : Works mem P (roleAt role) render g x ns n p vs y) (hw : WholeConf F x.1)
    (hsince : After P n.since x) {c : Conf (Tree.form M)} (hs : Writes P x.1 c) (t : mem.Ref) (ht : mem.Has (x.1.world mem) t)
    (hne : mem.cell (c.world mem) t ≠ mem.cell (x.1.world mem) t) : n.own t ∨ mem.New (y.1.world mem) (x.1.world mem) t := by
  have hfixed := fun hf : Fixed P n.since t => hne (hf x hsince c hs)
  obtain ⟨⟨now, b⟩, o⟩ := x
  cases now with
  | function f q w =>
    exfalso
    cases writes_moves hs with
    | goes => exact hne rfl
    | @runs _ _ op vs _ _ _ =>
      refine hne ?_
      show mem.cell (mem.world (M.start op vs w)) t = _
      rw [hF.world_start]; rfl
    | returns _ hb => rw [goesBack_world hF hb] at hne; exact hne rfl
  | instr g' =>
    have hsees := K .looks h rfl
    have hwhole : F.whole g' := by cases hw with | instr _ hu _ => exact hu
    have seen {w : M.World} (hg : (M.step g').world? mem = some w) (hc : c.world mem = w) : n.own t ∨ mem.New (y.1.world mem) (mem.world g') t := by
      rcases hF.changed_seen hsees hwhole hg ht (hc ▸ hne) with hv | hv
      · exact absurd hv.2.2 hfixed
      · exact hv
    cases writes_moves hs with
    | next hg => exact seen (by rw [hg]; rfl) rfl
    | gets hg => exact absurd hg (K .asks h rfl)
    | calls hg => exact seen (by rw [hg]; rfl) rfl
    | ends hg hb => exact seen (by rw [hg]; rfl) (goesBack_world hF hb)

/-- What an instruction of a render has done after one more step. -/
theorem work_went (hF : F.Lawful) {G : M.Fn → Guide M.Op M.Ask} (K : Kept (mem := mem) P (roleAt role) F render R g) {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))}
    (hT : Told P (roleAt role) g x ns) (hw : WholeConf F x.1) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ : M.World}
    {y : State (F := Tree.form M) mem} {above b : List (Layer (Tree.form M))} (hrender : render f) (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x)
    (hi : Inner role render n f p w₀ ns x.1.now above x.2) {c : Conf (Tree.form M)} (hs : Writes P x.1 c) :
    Went P render role κ n f p vs w₀ y (x.2.after P x.1) (c.world mem) := by
  obtain ⟨⟨now, below⟩, o⟩ := x
  have hconf := h.conf
  simp only at hconf
  subst hconf
  have hfn : n.fn = f := h.top.fn
  obtain ⟨a, r, hns, hlen⟩ := hi.notes
  obtain ⟨b₀, hy⟩ := h.start
  have hyw : y.1.world mem = w₀ := by rw [hy]; rfl
  have hworks : (roleAt role f p).isHook = false → Works mem P (roleAt role) render g (⟨now, above ++ .function f p :: b⟩, o) ns n p vs y := fun hh =>
    ⟨hT, by rw [hns]; exact List.mem_append_right _ List.mem_cons_self, by rw [hfn]; exact hrender, h.now, by rw [hfn]; exact hh⟩
  obtain ⟨c₀, hc₀, hbegan⟩ := h.began
  refine ⟨?_, fun t ht => writes_has hF hs (h.has t ht), fun hh t ht hne => ?_, fun {h' t} hr hm => ?_, fun ht hf => (hf _ h.after c hs).trans (h.kept ht hf), fun hr t ho hv =>
    have ⟨h₁, h₂⟩ := h.given hr t ho hv; ⟨(h₂ c₀ hc₀ _ hbegan c hs).trans h₁, h₂⟩⟩
  · rcases holds_step hF h.holds h.layers h.stays.closed hs with ⟨now'', above'', he, h₁, h₂, h₃⟩ | ⟨_, e, w', hb, _, hst, _⟩
    · exact stays_trans h.has (fun t => writes_has hF hs) h.stays h₃
    · have hw' := goesBack_world (mem := mem) hF hb
      rw [hw']
      exact stays_trans h.has (fun t ht => hw' ▸ writes_has hF hs ht) h.stays hst
  · by_cases hbefore : mem.cell ((⟨now, above ++ .function f p :: b⟩ : Conf (Tree.form M)).world mem) t = mem.cell w₀ t
    · have hne' : mem.cell (c.world mem) t ≠ mem.cell ((⟨now, above ++ .function f p :: b⟩ : Conf (Tree.form M)).world mem) t := by rw [hbefore]; exact hne
      have hnew {q : Prop} (h' : mem.New (y.1.world mem) ((⟨now, above ++ .function f p :: b⟩ : Conf (Tree.form M)).world mem) t) : q := absurd ht (hyw ▸ h'.1)
      refine ⟨(K.changes hF (hworks hh) hw (After.trans h.top.since h.after) hs t (h.has t ht) hne').elim id hnew, fun hcalls => ?_⟩
      have := K .quiet (hworks hh) (by rw [hfn]; exact hcalls) hs t (h.has t ht) hne'
      rw [hfn] at this
      exact this.elim hnew id
    · exact h.changes hh ht hbefore
  · rcases after_made hm with hm | ⟨q, u, b', e, c₁, cs, hc, _, hcalls, hnot, hthere⟩
    · exact (h.made hr hm).imp_right fun h => ⟨h.1, h.2.1, writes_has hF hs h.2.2⟩
    · cases hc
      obtain ⟨as, bs, hcs, hclen, hcw⟩ := hi.calls
      have hc₁ : c₁ ∈ as := by
        cases as with
        | nil => cases hclen
        | cons a as => rw [hcs] at hcalls; cases hcalls; exact List.mem_cons_self
      refine .inr ⟨?_, fun hw => hnot (hcw c₁ hc₁ t hw), writes_has hF hs hthere⟩
      cases hh : (roleAt role f p).isHook with
      | true => rfl
      | false => exact absurd hr (hi.alone hh (h', q) List.mem_cons_self)

/-- After a step while an instruction of a render runs, it is still running, or it has ended and the render goes on. -/
theorem work_goes (hF : F.Lawful) {G : M.Fn → Guide M.Op M.Ask} (K : Kept (mem := mem) P (roleAt role) F render R g) {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))}
    (hT : Told P (roleAt role) g x ns) (hw : WholeConf F x.1) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op}
    {vs : List M.Value} {w₀ : M.World} {y : State (F := Tree.form M) mem} {above b : List (Layer (Tree.form M))} (hrender : render f)
    (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) (hi : Inner role render n f p w₀ ns x.1.now above x.2) (hl : Layered (isFunction x.1.now) x.1.below) {c : Conf (Tree.form M)} (hs : Writes P x.1 c)
    (hk : x.2.Leaves x.1 c) :
    (∃ above', WorkAt P G role render F κ here sites n f p op vs w₀ y above' b (c, x.2.after P x.1) ∧
      Inner role render n f p w₀ (notes P (roleAt role) x (c, x.2.after P x.1) ns) c.now above' (x.2.after P x.1)) ∨
    above = [] ∧ ∃ g' e w', x.1.now = .instr g' ∧ M.step g' = .ends e w' ∧ c = ⟨.function f (after p e) w', b⟩ ∧ Ended P render role κ n f p vs w₀ y (x.2.after P x.1) e w' := by
  have E := work_went hF K hT hw hrender h hi hs
  obtain ⟨⟨now, below⟩, o⟩ := x
  have hconf := h.conf
  simp only at hconf
  subst hconf
  have hfn : n.fn = f := h.top.fn
  obtain ⟨a, r, hns, hlen⟩ := hi.notes
  have hafter : After P y (c, o.after P ⟨now, above ++ .function f p :: b⟩) := h.after.more (.writes hs hk)
  rcases inner_goes hF (role := role) (render := render) hi hl (fun t ht => h.has t ht) hs (fun hh g' f' us u hg' hc =>
      K .alone ⟨hT, by rw [hns]; exact List.mem_append_right _ List.mem_cons_self, by rw [hfn]; exact hrender, h.now, by rw [hfn]; exact hh⟩ hg' hc)
      (x' := (c, o.after P ⟨now, above ++ .function f p :: b⟩)) with ⟨now', above', rfl, hi'⟩ | ⟨rfl, g', e, w', rfl, hg', rfl⟩
  · rcases holds_step hF h.holds h.layers h.stays.closed hs with ⟨now'', above'', he, h₁, h₂, h₃⟩ | ⟨_, e, w', hb, _, _, _⟩
    · have he₁ : now' = now'' := congrArg Conf.now he
      have he₂ : above' ++ .function f p :: b = above'' ++ .function f p :: b := congrArg Conf.below he
      subst he₁
      obtain rfl := List.append_cancel_right he₂
      have hww := with_with (mem := mem) (V := Given κ w₀ vs) (u₀ := w₀) (fun t => h.has t) (fun t => writes_has hF hs (t := t))
      refine .inl ⟨above', ⟨h.now, h.start, h.top, h.runs, hafter, h.began.imp fun _ h => ⟨h.1, h.2.more (.writes hs hk)⟩, rfl, ?_, ?_, E.stays, E.has, E.changes, E.made, E.kept, E.given⟩, hi'⟩
      · rw [hww] at h₁; exact h₁
      · intro l hl; have := h₂ l hl; rw [hww] at this; exact this
    · -- it has ended, but there is still something above the render
      exfalso
      have := congrArg List.length (congrArg Conf.below (Stage.next.inj hb))
      simp only at this
      simp only [List.length_append, List.length_cons] at this
      omega
  · refine .inr ⟨rfl, g', e, w', rfl, hg', rfl, E, ?_⟩
    have h₁ := (hF.ends_holds h.holds h.stays.closed hg').1
    have hww := with_with (mem := mem) (V := Given κ w₀ vs) (u₀ := w₀) (u := mem.world g') (u' := w') (fun t => h.has t) (fun t ht => hF.step_has (by rw [hg']; rfl) ht)
    have h₁ : Only mem.onValue (with_ mem (with_ mem (Given κ w₀ vs) w₀ (mem.world g')) (mem.world g') w') e.val := h₁
    rw [hww] at h₁
    exact h₁

end ReactCompiler.Blocks
