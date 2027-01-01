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
variable (P) (G : M.Fn → Guide M.Op M.Ask) (role : M.Fn → Action M.Op → Role) (render : M.Fn → Bool) (F : Footing mem)

/-- A render `n` of `f`, with `k` layers below it, is at `p`, or its instruction there is running. -/
inductive Stands (κ : Marks mem) (here : Site) (sites : List Site) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (k : Nat) :
    State (F := Tree.form M) mem → List (Note mem (Tree.form M)) → Prop where
  | top {w b o ns} (h : TopAt P G role render κ here sites n f p w (⟨.function f p w, b⟩, o)) (hk : b.length = k) : Stands κ here sites n f p k (⟨.function f p w, b⟩, o) (n :: ns)
  | works {op vs w₀ y above b x ns} (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) (hi : Inner role render n f p w₀ ns x.1.now above x.2) (hk : b.length = k) :
      Stands κ here sites n f p k x ns

/-- The world when the running instruction of a render began, or the one of now. -/
def _root_.ReactCompiler.Rules.Note.last (n : Note mem (Tree.form M)) (x : State (F := Tree.form M) mem) : M.World := match n.now with
  | none => x.1.world mem
  | some (_, _, y) => y.1.world mem

/-- How the marks and the note of a render go on with a step from `x` to `x'`: they stay, or its instruction has ended. -/
inductive Turned (κ : Marks mem) (here : Site) (sites : List Site) (n : Note mem (Tree.form M)) (f : M.Fn) (p : At M) (x x' : State (F := Tree.form M) mem) :
    Marks mem → Note mem (Tree.form M) → Prop where
  | same {m} (hl : ({ n with now := m } : Note mem (Tree.form M)).last x' = n.last x) : Turned κ here sites n f p x x' κ { n with now := m }
  | ended {vs op y w₀ w'} (top : TopAt P G role render κ here sites { n with now := none } f p w₀ y) (hr : turn p = .runs op vs) (hn : n.now = some (p, vs, y)) (hy : y.1.world mem = w₀)
      (hw : x'.1.world mem = w') (hhas : ∀ t, mem.Has w₀ t → mem.Has w' t) (hrest : (roleAt role f p).isHook = false → mem.rest w' = mem.rest w₀) :
      Turned κ here sites n f p x x' (marked κ here.region (roleAt role f p) vs w₀ w') (n.done (roleAt role) x')

end

/-- In a block there are no new sites. -/
def Near (p : At M) (here : Site) (sites : List Site) (here' : Site) (sites' : List Site) : Prop :=
  (∀ s body rest around v, p ≠ .inside (.stmts (.scope s body :: rest)) around v) → here.block = true → ∀ σ ∈ here' :: sites', σ ∈ here :: sites

/-- The regions that aren't over. Code that has come to its end has no region any more. -/
def leftRegions (here : Site) (sites : List Site) : At M → List Nat
  | .inside (.stmts []) around _ => laterRegions sites around
  | p => placeRegions here sites p

theorem left_place {here : Site} {sites : List Site} {p : At M} : ∀ b ∈ leftRegions here sites p, b ∈ placeRegions here sites p := fun b hb => by
  cases p with
  | inside now around v => cases now with
    | stmts ss => cases ss with
      | nil => exact List.mem_cons_of_mem _ hb
      | cons => exact hb
    | _ => exact hb
  | _ => exact hb

theorem left_runs {here : Site} {sites : List Site} {p : At M} {op : M.Op} {vs : List M.Value} (h : turn p = .runs op vs) : leftRegions here sites p = placeRegions here sites p := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := runs_place h; rfl

/-- A region is over: no code of it is left. Objects of regions 0 and 1 are never changed. -/
def RegionOver (here : Site) (sites : List Site) (p : At M) (b : Nat) : Prop := b ∉ leftRegions here sites p ∨ b = 0 ∨ b = 1

theorem RegionOver.less {here here' : Site} {sites sites' : List Site} {p p' : At M} {b : Nat} (h : RegionOver here sites p b)
    (hs : ∀ c ∈ leftRegions here' sites' p', c ∈ leftRegions here sites p) : RegionOver here' sites' p' b := h.imp_left fun h hm => h (hs b hm)

theorem RegionOver.place {here : Site} {sites : List Site} {p : At M} {b : Nat} {op : M.Op} {vs : List M.Value} (h : RegionOver here sites p b) (hp : turn p = .runs op vs) :
    b ∉ placeRegions here sites p ∨ b = 0 ∨ b = 1 := h.imp_left fun h => by rwa [left_runs hp] at h

section
variable {G : M.Fn → Guide M.Op M.Ask} {role : M.Fn → Action M.Op → Role} {render : M.Fn → Bool} {R : React M} (hF : F.Lawful) {g : M.Going} (K : Kept (mem := mem) P (roleAt role) F render R g)
  (hcheck : ∀ f, render f → Passes (role f) (G f) (P f))
include hF K hcheck

omit hF K in
theorem check_holds {f : M.Fn} (hf : render f) : stmtsFlat (P f).body = true ∧ ((blockIds (P f)).Nodup ∧ ∀ b ∈ stmtsBlocks (P f).body, 1 < b.1.id) ∧
    (∀ x ∈ (P f).context ++ (P f).params.map (·.place), (G f).home x.decl = none) ∧
    (∀ b ∈ regionIds (P f), b ∈ (G f).holds 1) ∧ stmtsOK (G f) (role f) (blockIds (P f)) (regionIds (P f)) {} [] [] (P f).body = true := by
  have := (hcheck f hf).agrees
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, within_iff, Option.isNone_iff_eq_none] at this
  exact ⟨this.1.1.1.1.1.1, ⟨this.1.1.1.1.1.2, fun b hb => Nat.blt_eq.mp (this.1.1.1.1.2 _ (List.mem_map.2 ⟨b, hb, rfl⟩))⟩, this.1.1.1.2, this.1.1.2, this.2⟩

omit hF K in
/-- No hook gets the objects of a block for anybody to change, and none of those that nobody changes. -/
theorem check_lent {f : M.Fn} (hf : render f) : ∀ b ∈ (G f).lent, b ∉ blockIds (P f) ∧ b ≠ 1 := fun b hb => by
  have := (hcheck f hf).agrees
  simp only [agrees, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, beq_eq_false_iff_ne] at this
  exact this.1.2 b hb

omit hF K hcheck in
/-- Code that was given up is no block. -/
theorem newSites_region {G : Guide M.Op M.Ask} {role : Action M.Op → Role} {blocks all : List Nat} {R : List Nat → M.Value → Prop} {H : Nat → Prop} {here : Site} {sites : List Site}
    {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} (h : PlaceOK G role blocks all R H here sites (.inside now around v)) : ∀ σ ∈ newSites here now, σ.region ∉ blocks := by
  cases now with
  | stmts ss => cases ss with
    | nil => exact fun _ h => by cases h
    | cons s rest => cases s with
      | prunedScope s body =>
        intro σ hσ
        simp only [newSites] at hσ
        split at hσ
        · cases hσ
        · next hb =>
          cases List.mem_singleton.1 hσ
          obtain ⟨⟨⟨_, _, _, _, hs⟩, _⟩, _⟩ := h
          simp only [stmtsOK, stmtOK, Bool.and_eq_true] at hs
          have := hs.1
          rw [ite_eq_right hb] at this
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
          exact this.1.1.2
      | _ => exact fun _ h => by cases h
  | _ => exact fun _ h => by cases h

omit hF K hcheck in
theorem newSites_block {here : Site} (hb : here.block = true) (now : Tree.Now M) : newSites here now = [] := by
  cases now with
  | stmts ss => cases ss with
    | nil => rfl
    | cons s rest => cases s with
      | prunedScope => simp only [newSites, hb, if_true]
      | _ => rfl
  | _ => rfl

omit K in
/-- A block of a render begins. Its site has the regions that aren't over then. -/
theorem top_begins {f : M.Fn} (hf : render f) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)}
    {around : List (Frame M.Op M.Ask)} {v : Vars M} {w : M.World} {b : List (Layer (Tree.form M))} {o : Past mem}
    (h : TopAt P G role render κ here sites n f (.inside (.stmts (.scope s body :: rest)) around v) w (⟨.function f (.inside (.stmts (.scope s body :: rest)) around v) w, b⟩, o))
    (ha : After P (⟨.function f (.inside (.stmts (.scope s body :: rest)) around v) w, b⟩, o) (⟨.function f (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) w, b⟩, o)) :
    ∃ later, s.id ∉ later ∧ TopAt P G role render κ { region := s.id, block := true, open_ := later } (here :: here :: sites) n f (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) w
        (⟨.function f (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) w, b⟩, o) ∧
      (∀ c ∈ placeRegions { region := s.id, block := true, open_ := later } (here :: here :: sites) (.inside (.stmts body) (.scope s :: .stmts rest :: around) v),
        c ∈ leftRegions here sites (.inside (.stmts (.scope s body :: rest)) around v)) ∧
      ∀ c ∈ leftRegions here sites (.inside (.stmts (.scope s body :: rest)) around v), c = s.id ∨ c ∈ later := by
  obtain ⟨hnodup, hone⟩ := (check_holds hcheck hf).2.1
  obtain ⟨hblock, later, reads, hl, ⟨hid, hin⟩, hr, hscope, hbody, haround⟩ := begin_ok h.seen
  have hfl : ((stmtsBlocks body).isEmpty = true ∧ stmtsFlat body = true) ∧ stmtsFlat rest = true := by
    have := h.code.2.1
    simpa only [nowFlat, stmtsFlat, stmtFlat, Bool.and_eq_true] using this
  have hnil : stmtsBlocks body = [] := List.isEmpty_iff.1 hfl.1.1
  have hcode : Code P f (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) := by
    refine ⟨List.Sublist.trans ?_ h.code.1, hfl.1.2, framesFlat_cons.2 ⟨rfl, framesFlat_cons.2 ⟨hfl.2, h.code.2.2⟩⟩⟩
    simp only [blocksAt, codeBlocks, nowBlocks, framesBlocks, frameBlocks, stmtsBlocks, stmtBlocks, hnil, List.nil_append, List.cons_append]
    exact List.sublist_cons_self _ _
  have hblocks : blocksAt (.inside (.stmts (.scope s body :: rest)) around v) = (s, body) :: blocksAt (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) := by
    simp only [blocksAt, codeBlocks, nowBlocks, framesBlocks, frameBlocks, stmtsBlocks, stmtBlocks, hnil, List.nil_append, List.cons_append]
  have hregions : ∀ c ∈ placeRegions { region := s.id, block := true, open_ := later } (here :: here :: sites) (.inside (.stmts body) (.scope s :: .stmts rest :: around) v),
      c ∈ leftRegions here sites (.inside (.stmts (.scope s body :: rest)) around v) := fun c hc => by
    simp only [leftRegions, placeRegions, nowRegions, laterRegions, frameRegions, stmtsRegions, stmtRegions, List.nil_append, List.cons_append, List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with hc | hc | hc | hc | hc | hc
    · exact .inr (.inl hc)
    · exact .inr (.inr (.inl (.inl hc)))
    · exact .inl hc
    · exact .inl hc
    · exact .inr (.inr (.inl (.inr hc)))
    · exact .inr (.inr (.inr hc))
  refine ⟨later, hid, ⟨h.fn, h.now, ⟨⟨⟨_, _, fun _ h => h, fun _ h => h, by rw [stmtsOK_any _ [] _ [] body hnil]; exact hbody⟩, haround, ?_⟩,
      fun x a hx => ⟨(h.seen.2.1 x a hx).1, fun c hc b hb => (h.seen.2.1 x a hx).2 c hc b (by rw [hblocks]; exact List.mem_cons_of_mem _ hb)⟩, fun _ _ e => by cases e⟩, hcode, h.heap, h.own,
    fun ho hk => Fixed.later (h.fixed ho hk) ha, h.made, h.mine, h.whole, fun c hc => h.regions c (left_place c (hregions c hc)), fun b hb => ?_, h.since.trans ha,
    known_goes h.known rfl⟩, hregions, fun c hc => ?_⟩
  · show SiteIn _ _ (.scope s :: .stmts rest :: around)
    exact ⟨rfl, rfl, fun c hc => hl c hc⟩
  · obtain ⟨h₁, h₂⟩ := h.fresh b (by rw [hblocks]; exact List.mem_cons_of_mem _ hb)
    refine ⟨h₁, fun σ hσ => ?_⟩
    rcases List.mem_cons.1 hσ with rfl | hσ
    · have hsub := h.code.1
      rw [hblocks] at hsub
      have := (hsub.map (·.1.id)).nodup (show ((stmtsBlocks (P f).body).map (·.1.id)).Nodup from hnodup)
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
      exact fun e => this.1 b hb e.symm
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact h₂ _ List.mem_cons_self
      · exact h₂ σ hσ
  · simp only [leftRegions, placeRegions, nowRegions, stmtsRegions, stmtRegions, List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with hc | hc | (hc | hc) | hc
    · exact .inr (hl c (by rw [hc]; exact List.mem_append_left _ List.mem_cons_self))
    · exact .inl hc
    · exact .inl (hin c hc)
    · exact .inr (hl c (List.mem_append_left _ (List.mem_cons_of_mem _ hc)))
    · exact .inr (hl c (List.mem_append_right _ hc))

omit K in
/-- A turn of a render that runs no instruction. -/
theorem top_goes {f : M.Fn} (hf : render f) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {p p' : At M} {w : M.World} {b : List (Layer (Tree.form M))} {o : Past mem}
    (h : TopAt P G role render κ here sites n f p w (⟨.function f p w, b⟩, o)) (hp : turn p = .goes p')
    (ha : After P (⟨.function f p w, b⟩, o) (⟨.function f p' w, b⟩, o)) :
    ∃ here' sites', TopAt P G role render κ here' sites' n f p' w (⟨.function f p' w, b⟩, o) ∧ (∀ c ∈ leftRegions here' sites' p', c ∈ leftRegions here sites p) ∧ Near p here sites here' sites' := by
  have build {here' : Site} {sites' : List Site} (hs : Seen P G role f κ w here' sites' p') (hc : Code P f p') (hr : ∀ c ∈ placeRegions here' sites' p', c ∈ leftRegions here sites p)
      (hfresh : ∀ b ∈ blocksAt p', (∀ t, κ t ≠ some b.1.id) ∧ ∀ σ ∈ here' :: sites', σ.region ≠ b.1.id) (hnear : Near p here sites here' sites') :
      ∃ here' sites', TopAt P G role render κ here' sites' n f p' w (⟨.function f p' w, b⟩, o) ∧ (∀ c ∈ leftRegions here' sites' p', c ∈ leftRegions here sites p) ∧
        Near p here sites here' sites' :=
    ⟨here', sites', ⟨h.fn, h.now, hs, hc, h.heap, h.own, fun ho hk => Fixed.later (h.fixed ho hk) ha, h.made, h.mine, h.whole, fun c hc => h.regions c (left_place c (hr c hc)), hfresh,
      h.since.trans ha, known_goes h.known hp⟩, fun c hc => hr c (left_place c hc), hnear⟩
  have hH : ∀ σ ∈ here :: sites, Begun p σ.region := fun σ hσ b hb e => (h.fresh b hb).2 σ hσ e.symm
  cases p with
  | ends | stops => cases hp
  | inside now around v =>
    by_cases hb : ∃ s body rest, now = .stmts (.scope s body :: rest)
    · obtain ⟨s, body, rest, rfl⟩ := hb
      cases hp
      obtain ⟨later, _, htop, hr, _⟩ := top_begins hF hcheck hf h ha
      exact ⟨_, _, htop, fun c hc => hr c (left_place c hc), fun hn => absurd rfl (hn s body rest around v)⟩
    · have hb' : ∀ s body rest, now ≠ .stmts (.scope s body :: rest) := fun s body rest e => hb ⟨s, body, rest, e⟩
      have hturn := h.code.turn hp fun s body rest around' v' e => by cases e; exact hb' s body rest rfl
      obtain ⟨here', sites', hs, hsites, hr⟩ : GoesOn (G f) (role f) (blockIds (P f)) (regionIds (P f)) (Reached mem κ w) (Begun (.inside now around v)) (newSites here now ++ here :: sites)
          (leftRegions here sites (.inside now around v)) p' := by
        by_cases hnil : now = .stmts []
        · subst hnil
          obtain ⟨h', s', h₁, h₂, h₃⟩ := done_ok h.seen.1.2.1 h.seen.2.1 hp
          exact ⟨h', s', h₁, fun σ hσ => List.mem_append_right _ (List.mem_cons_of_mem _ (h₂ σ hσ)), h₃⟩
        · have : leftRegions here sites (.inside now around v) = placeRegions here sites (.inside now around v) := by
            cases now with
            | stmts ss => cases ss with
              | nil => exact absurd rfl hnil
              | cons => rfl
            | _ => rfl
          rw [this]
          exact turn_ok (reached_allows hF κ w) hH h.seen h.code.2.1 hp hb' fun e => by subst e; exact h.got
      refine build (hs.mono (fun _ _ h => h) fun c hc b hb => hc b (hturn.2.1.subset hb)) hturn.1 hr (fun b hb => ?_) fun _ hb σ hσ => by have := hsites σ hσ; rwa [newSites_block hb] at this
      obtain ⟨h₁, h₂⟩ := h.fresh b (hturn.2.1.subset hb)
      refine ⟨h₁, fun σ hσ => (List.mem_append.1 (hsites σ hσ)).elim (fun hσ e => newSites_region h.seen σ hσ ?_) (h₂ σ)⟩
      rw [e]
      exact List.mem_map.2 ⟨b, hturn.1.1.subset hb, rfl⟩

omit hF K hcheck in
/-- The site of the code that runs now. -/
theorem stands_site {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {now : Tree.Now M} {around : List (Frame M.Op M.Ask)} {v : Vars M} {k : Nat}
    {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (h : Stands P G role render F κ here sites n f (.inside now around v) k x ns) : SiteIn here sites around := by
  cases h with
  | top h => exact h.seen.1.2.2
  | works h => exact h.top.seen.1.2.2

/-- While an instruction of a render runs, what a region has made that is over stays as it is. -/
theorem work_settled {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {op : M.Op} {vs : List M.Value} {w₀ : M.World}
    {y : State (F := Tree.form M) mem} {above b : List (Layer (Tree.form M))} {x : State (F := Tree.form M) mem} (hf : render f)
    (h : WorkAt P G role render F κ here sites n f p op vs w₀ y above b x) {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : RegionOver here sites p i) (hl : i ∉ (G f).lent) :
    mem.cell (x.1.world mem) t = mem.cell w₀ t :=
  (marked_settled hF h.top h.runs h.went (check_holds hcheck hf).2.2.2.1 hi (ho.place h.runs) hl).1

/-- What a region has made that is over is not changed by the next step. -/
theorem stands_same {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) (hw : WholeConf F x.1) {κ : Marks mem} {here : Site} {sites : List Site}
    {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {k : Nat} (hf : render f) (h : Stands P G role render F κ here sites n f p k x ns) {c : Conf (Tree.form M)} (hs : Writes P x.1 c)
    {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : RegionOver here sites p i) (hl : i ∉ (G f).lent) : mem.cell (c.world mem) t = mem.cell (x.1.world mem) t := by
  cases h with
  | @top w b o ns h hb =>
    cases writes_moves hs with
    | goes => rfl
    | @runs _ _ op vs _ _ hp =>
      show mem.cell (mem.world (M.start op vs w)) t = _
      rw [hF.world_start]; rfl
    | returns _ hb' => rw [goesBack_world hF hb']; rfl
  | works h hin hb =>
    exact ((marked_settled hF h.top h.runs (work_went hF K hT hw hf h hin hs) (check_holds hcheck hf).2.2.2.1 hi (ho.place h.runs) hl).1).trans (work_settled hF K hcheck hf h hi ho hl).symm

/-- After a step of the run a render that was running still is, and what its regions have made that are over is as it was, or it has ended and nobody changes what it has made. -/
theorem stands_writes {x : State (F := Tree.form M) mem} {ns : List (Note mem (Tree.form M))} (hT : Told P (roleAt role) g x ns) (hlay : Layered (isFunction x.1.now) x.1.below)
    (hw : WholeConf F x.1) {κ : Marks mem} {here : Site} {sites : List Site} {n : Note mem (Tree.form M)} {f : M.Fn} {p : At M} {k : Nat} (hf : render f)
    (h : Stands P G role render F κ here sites n f p k x ns) {c : Conf (Tree.form M)} (hs : Writes P x.1 c) (hk : x.2.Leaves x.1 c) :
    (∃ κ' here' sites' n' p', Stands P G role render F κ' here' sites' n' f p' k (c, x.2.after P x.1) (notes P (roleAt role) x (c, x.2.after P x.1) ns) ∧
      (Turned P G role render κ here sites n f p x (c, x.2.after P x.1) κ' n' ∧ Near p here sites here' sites') ∧
      ∀ t i, κ t = some i → RegionOver here sites p i → i ∉ (G f).lent → mem.cell (c.world mem) t = mem.cell (x.1.world mem) t ∧
        (κ' t = some i ∧ RegionOver here' sites' p' i ∨ Fixed P (c, x.2.after P x.1) t)) ∨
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
      obtain ⟨here', sites', h', hr, hnear⟩ := top_goes hF hcheck hf h hp hstep
      exact .inl ⟨κ, here', sites', n, p', .top h' hb, ⟨.same (m := n.now) (by simp only [Note.last, h.now]; rfl), hnear⟩, fun t i hi ho _ => ⟨rfl, .inl ⟨hi, ho.less hr⟩⟩⟩
    | @runs _ _ op vs _ _ hp =>
      have hturn : (Tree.form M).turn (P f) p = .runs op vs := hp
      have hafter : o.after P ⟨.function f p w, b⟩ = o := by simp only [Past.after, hturn]
      have hnotes : notes P (roleAt role) (⟨.function f p w, b⟩, o) (⟨.instr (M.start op vs w), .function f p :: b⟩, o.after P ⟨.function f p w, b⟩) (n :: ns) =
          { n with now := some (p, vs, (⟨.function f p w, b⟩, o)) } :: ns := by simp only [notes, hturn]
      simp only at hstep ⊢
      rw [hafter] at hstep hnotes ⊢
      rw [hnotes]
      have hwork := work_begins hF h hp (fun hr t ho hreach c hc => K .given (n := n) hT hf hp hr hc t ho hreach) hstep rfl
      refine .inl ⟨κ, here, sites, _, p, .works hwork ⟨⟨[], ns, rfl, rfl⟩, ⟨[], o.calls, rfl, rfl, fun _ h => by cases h⟩, fun _ _ h => by cases h⟩ hb, ⟨.same (by simp only [Note.last, h.now]), fun _ _ _ h => h⟩, fun t i hi ho _ => ⟨?_, .inl ⟨hi, ho⟩⟩⟩
      show mem.cell (mem.world (M.start op vs w)) t = _
      rw [hF.world_start]; rfl
    | @returns _ _ e _ _ _ hp hb' =>
      refine .inr ⟨?_, fun t i hi => ?_⟩
      · cases b with
        | nil => cases hb'
        | cons l b => cases l <;> cases hb' <;> (simp only [List.length_cons] at hb; show b.length < k; omega)
      · exact ⟨by rw [goesBack_world hF hb']; rfl, K .ended hT hf hp hs t (h.own hi)⟩
  | @works op vs w₀ y above b _ _ h hi hb =>
    have hsettled := fun {t : mem.Ref} {i : Nat} (hi : κ t = some i) (ho : RegionOver here sites p i) (hl : i ∉ (G f).lent) => work_settled hF K hcheck hf h hi ho hl
    rcases work_goes hF K hT hw hf h hi hlay hs hk with ⟨above', h', hi'⟩ | ⟨rfl, g', e, w', hnow, hg', rfl, hE⟩
    · refine .inl ⟨κ, here, sites, n, p, .works h' hi' hb, ⟨.same (m := n.now) (by simp only [Note.last, h.now]), fun _ _ _ h => h⟩, fun t i hi ho hl => ⟨?_, .inl ⟨hi, ho⟩⟩⟩
      exact (work_settled hF K hcheck hf h' hi ho hl).trans (hsettled hi ho hl).symm
    · -- the instruction has ended
      have hruns := h.runs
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
      have hbegan := h.began.imp fun _ h => And.intro h.1 (h.2.trans hstep)
      obtain ⟨here', sites', htop, hsites, hr⟩ := marked_top hF h.top h.runs hE hG (fun b hb e => by
        have := (check_holds hcheck hf).2.1.2 b hb
        omega) h.now hyw (x' := (⟨.function f (after p e) w', b⟩, o.after P ⟨.instr g', [] ++ .function f p :: b⟩)) rfl
        hwhole.1 hwhole.2 (fun hh => (K .rest (hworks hh) rfl hg').trans (by rw [hyw]))
        (fun hr v he => by
          have := K .reads (hworks (by rw [hr]; rfl)) (by rw [hfn]; exact hr) rfl (he ▸ hg')
          rw [hyw] at this; exact this)
        (fun hr v he => K .computes (hworks (by rw [hr]; rfl)) (by rw [hfn]; exact hr) rfl (he ▸ hg'))
        (fun hr v he => by
          have := K .makes (hworks (by rcases hr with hr | hr <;> rw [hr] <;> rfl)) (by rw [hfn]; exact hr.imp_right .inr) rfl (he ▸ hg')
          rw [hyw] at this; exact this)
        (fun hr v he => K .closes (hworks (by rcases hr with hr | hr <;> rw [hr] <;> rfl)) (by rw [hfn]; exact hr) rfl (he ▸ hg'))
        (fun hr t ht => K .elements (hworks (by rcases hr with hr | hr <;> rw [hr] <;> rfl)) (by rw [hfn]; exact hr) rfl hg' hs hk t (by rw [hyw]; exact ht)) hafter hbegan
      simp only
      rw [hnotes]
      refine .inl ⟨_, here', sites', _, after p e, .top htop hb, ⟨.ended h.top h.runs h.now hyw rfl hE.has fun hh => (K .rest (hworks hh) rfl hg').trans (by rw [hyw]),
        fun _ _ => hsites⟩, fun t i hi ho hl => ?_⟩
      obtain ⟨h₁, h₂⟩ := marked_settled hF h.top h.runs hE.toWent hG hi (ho.place h.runs) hl
      exact ⟨h₁.trans (hsettled hi ho hl).symm, h₂.imp (fun h => ⟨h, ho.less fun c hc => by rw [left_runs hruns]; exact hr c (left_place c hc)⟩) fun h => hbegan.elim fun c hc => Fixed.later (h c hc.1) hc.2⟩

end

end ReactCompiler.Blocks
