import ReactCompiler.Blocks.Skip

/-!
# React counts

React finds the cache of a call by a ticket: which component it renders, and how many calls in it have asked before. So two calls with the same number have to be calls of the same function.
This module keeps the count for both runs (`Counted`), and shows that a call gets only what an earlier call of the same function has left (`gives_named`), when the program keeps the rules
about the calls of components and hooks (`Counts`).
-/

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)}

/-! ## Who has asked -/

/-- Those of these functions that ask for a cache. -/
def asking (P : Program (Tree.form M)) (hs : List M.Fn) : List M.Fn := hs.filter fun f => asks (P f)

theorem asking_append {hs hs' : List M.Fn} : asking P (hs ++ hs') = asking P hs ++ asking P hs' := List.filter_append ..

theorem asks_blocks {f : M.Fn} : asks (P f) = true ↔ stmtsBlocks (P f).body ≠ [] := by
  unfold asks
  rw [Bool.not_eq_true', Ne, ← List.isEmpty_iff, Bool.not_eq_true]

/-- In the first run `f` was called in a component that began in a world like that of the ticket, and as many calls had asked before as it says. -/
def Asked (L : Likeness M) (P : Program (Tree.form M)) (l : List (M.World × List M.Fn)) (f : M.Fn) (t : Ticket M) : Prop :=
  ∃ a ∈ l, (∃ m, L.world m a.1 t.began) ∧ (asking P a.2)[t.number]? = some f

/-- What was rendered only gets more. -/
def Grows (P : Program (Tree.form M)) (l l' : List (M.World × List M.Fn)) : Prop := ∀ a ∈ l, ∃ b ∈ l', b.1 = a.1 ∧ asking P a.2 <+: asking P b.2

theorem Grows.refl (l : List (M.World × List M.Fn)) : Grows P l l := fun a ha => ⟨a, ha, rfl, List.prefix_refl _⟩

theorem prefix_get {α : Type} {xs ys : List α} (h : xs <+: ys) {n : Nat} {a : α} (hx : xs[n]? = some a) : ys[n]? = some a := by
  obtain ⟨zs, rfl⟩ := h
  rw [List.getElem?_append_left (by
    rcases Nat.lt_or_ge n xs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx)]
  exact hx

theorem Asked.grows {l l' : List (M.World × List M.Fn)} (hg : Grows P l l') {f : M.Fn} {t : Ticket M} (h : Asked L P l f t) : Asked L P l' f t := by
  obtain ⟨a, ha, ⟨m, hm⟩, hn⟩ := h
  obtain ⟨b, hb, e, hp⟩ := hg a ha
  exact ⟨b, hb, ⟨m, e ▸ hm⟩, prefix_get hp hn⟩

/-- The running calls `fs`, with their tickets and caches, and with the same caches without the tickets. -/
inductive Tickets (L : Likeness M) (P : Program (Tree.form M)) (l : List (M.World × List M.Fn)) : List M.Fn → List (Ticket M × Cache M) → List (Cache M) → Prop where
  | nil : Tickets L P l [] [] []
  | cons {f t κ fs ts κs} (h : asks (P f) = true → Asked L P l f t) (hs : Tickets L P l fs ts κs) : Tickets L P l (f :: fs) ((t, κ) :: ts) (κ :: κs)

theorem Tickets.grows {l l' : List (M.World × List M.Fn)} (hg : Grows P l l') {fs : List M.Fn} {ts : List (Ticket M × Cache M)} {κs : List (Cache M)} (h : Tickets L P l fs ts κs) :
    Tickets L P l' fs ts κs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (fun ha => (h ha).grows hg) ih

/-- React's count goes together with what was rendered in the first run, `l`, in which the functions `fs` are running. `k` are the caches without the count. -/
structure Counted (L : Likeness M) (P : Program (Tree.form M)) (component : M.Fn → Bool) (l : List (M.World × List M.Fn)) (fs : List M.Fn) (K : Caches M) (k : Named M) : Prop where
  now : Tickets L P l fs K.now k.now
  left : ∀ t κ, K.left t κ → κ = .empty ∨ ∃ f, Asked L P l f t ∧ k.left f κ
  next : fs.any component = true → ∃ u hs tl t, l = (u, hs) :: tl ∧ K.next = some t ∧ (∃ m, L.world m u t.began) ∧ t.number = (asking P hs).length

/-! ## Nobody asks -/

/-- Between `l` and `l'` nobody has asked for a cache. When `on`, the same component is rendered all the time. -/
structure Still (P : Program (Tree.form M)) (on : Bool) (l l' : List (M.World × List M.Fn)) : Prop where
  grows : Grows P l l'
  top : on = true → ∀ u hs tl, l = (u, hs) :: tl → ∃ hs', l' = (u, hs') :: tl ∧ asking P hs' = asking P hs

theorem Still.refl (on : Bool) (l : List (M.World × List M.Fn)) : Still P on l l := ⟨.refl l, fun _ _ hs _ h => ⟨hs, h, rfl⟩⟩

theorem Still.trans {on : Bool} {l l' l'' : List (M.World × List M.Fn)} (h : Still P on l l') (h' : Still P on l' l'') : Still P on l l'' where
  grows a ha := by
    obtain ⟨b, hb, e, hp⟩ := h.grows a ha
    obtain ⟨c, hc, e', hp'⟩ := h'.grows b hb
    exact ⟨c, hc, e'.trans e, hp.trans hp'⟩
  top hon u hs tl hl := by
    obtain ⟨hs', hl', e⟩ := h.top hon u hs tl hl
    obtain ⟨hs'', hl'', e'⟩ := h'.top hon u hs' tl hl'
    exact ⟨hs'', hl'', e'.trans e⟩

theorem Counted.still {component : M.Fn → Bool} {l l' : List (M.World × List M.Fn)} {fs : List M.Fn} {K : Caches M} {k : Named M} (h : Counted L P component l fs K k)
    (hs : Still P (fs.any component) l l') : Counted L P component l' fs K k where
  now := h.now.grows hs.grows
  left t κ ht := (h.left t κ ht).imp_right fun ⟨f, hf, hk⟩ => ⟨f, hf.grows hs.grows, hk⟩
  next hon := by
    obtain ⟨u, us, tl, t, hl, ht, hw, hn⟩ := h.next hon
    obtain ⟨us', hl', e⟩ := hs.top hon u us tl hl
    exact ⟨u, us', tl, t, hl', ht, hw, by rw [e]; exact hn⟩

theorem running_names {component : M.Fn → Bool} {g : M.Going} {b : List (Layer (Tree.form M))} : running component b = (names (⟨.instr g, b⟩ : Conf (Tree.form M))).any component := by
  show b.any _ = ((layerFns b).map (·.1)).any component
  induction b with
  | nil => rfl
  | cons l b ih => cases l with
    | function f p => simp only [List.any_cons, layerFns, List.map_cons, ih]
    | instr => simpa only [List.any_cons, layerFns, Bool.false_or] using ih

/-- A call while a component is running. -/
theorem rendered_running {component render : M.Fn → Bool} {g : M.Going} {b : List (Layer (Tree.form M))} {f : M.Fn} {vs : List M.Value} {w u : M.World} {hs : List M.Fn}
    {l : List (M.World × List M.Fn)} (hg : M.step g = .calls f vs w) (hr : running component b = true) :
    rendered component render (⟨.instr g, b⟩ : Conf (Tree.form M)) ((u, hs) :: l) = (u, hs ++ if render f then [f] else []) :: l := by
  simp only [rendered, hg, hr]

theorem rendered_first {component render : M.Fn → Bool} {g : M.Going} {b : List (Layer (Tree.form M))} {f : M.Fn} {vs : List M.Value} {w : M.World}
    {l : List (M.World × List M.Fn)} (hg : M.step g = .calls f vs w) (hr : running component b = false ∨ l = []) :
    rendered component render (⟨.instr g, b⟩ : Conf (Tree.form M)) l = (w, if render f then [f] else []) :: l := by
  rcases hr with hr | rfl
  · simp only [rendered, hg, hr]
  · simp only [rendered, hg]
    cases running component b <;> rfl

theorem rendered_no {component render : M.Fn → Bool} {c : Conf (Tree.form M)} {l : List (M.World × List M.Fn)} (h : ∀ g f vs w, c.now = .instr g → M.step g ≠ .calls f vs w) :
    rendered component render c l = l := by
  obtain ⟨now, b⟩ := c
  cases now with
  | function => rfl
  | instr g =>
    cases hg : M.step g with
    | calls f vs w => exact absurd hg (h g f vs w rfl)
    | _ => simp only [rendered, hg]

theorem rendered_grows {component render : M.Fn → Bool} {c : Conf (Tree.form M)} {l : List (M.World × List M.Fn)} : Grows P l (rendered component render c l) := by
  by_cases h : ∃ g f vs w, c.now = .instr g ∧ M.step g = .calls f vs w
  · obtain ⟨g, f, vs, w, hn, hg⟩ := h
    obtain ⟨now, b⟩ := c
    simp only at hn; subst hn
    have first (hr : running component b = false ∨ l = []) : Grows P l (rendered component render (⟨.instr g, b⟩ : Conf (Tree.form M)) l) := by
      rw [rendered_first hg hr]
      exact fun a ha => ⟨a, List.mem_cons_of_mem _ ha, rfl, List.prefix_refl _⟩
    cases hr : running component b with
    | false => exact first (.inl hr)
    | true => cases l with
      | nil => exact first (.inr rfl)
      | cons a l =>
        obtain ⟨u, hs⟩ := a
        rw [rendered_running hg hr]
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨_, List.mem_cons_self, rfl, by rw [asking_append]; exact List.prefix_append _ _⟩
        · exact ⟨a, List.mem_cons_of_mem _ ha, rfl, List.prefix_refl _⟩
  · rw [rendered_no fun g f vs w hn hg => h ⟨g, f, vs, w, hn, hg⟩]; exact .refl l

/-- When nobody asks, the count stays. -/
theorem through_still {component render : M.Fn → Bool} {fs : List M.Fn} {g₀ : M.Going} {x y : Conf (Tree.form M) × Past mem} (h : Through P fs x y) {l : List (M.World × List M.Fn)}
    (hl : Renders P component render g₀ x l) : ∃ l', Renders P component render g₀ y l' ∧ Still P (fs.any component) l l' := by
  induction h generalizing l with
  | here => exact ⟨l, hl, .refl _ l⟩
  | reuses hc hs _ ih => exact ih (.reuses hl hc hs)
  | @writes c o c' y hs hk hcalls _ ih =>
    obtain ⟨l', hl', hs'⟩ := ih (.writes hl (.inl hs) hk)
    refine ⟨l', hl', Still.trans ⟨rendered_grows, fun hon u us tl hul => ?_⟩ hs'⟩
    subst hul
    by_cases h : ∃ g f vs w, c.now = .instr g ∧ M.step g = .calls f vs w
    · obtain ⟨g, f, vs, w, hn, hg⟩ := h
      obtain ⟨hb, hin⟩ := hcalls g f vs w hn hg
      obtain ⟨now, b⟩ := c
      simp only at hn; subst hn
      have hr : running component b = true := by
        rw [running_names (g := g)]
        obtain ⟨f', hf', hc⟩ := List.any_eq_true.1 hon
        exact List.any_eq_true.2 ⟨f', hin f' hf', hc⟩
      refine ⟨_, rendered_running hg hr, ?_⟩
      have hno : asks (P f) = false := Bool.eq_false_iff.2 fun h => asks_blocks.1 h hb
      rw [asking_append]
      have : asking P (if render f then [f] else []) = [] := by
        cases render f
        · rfl
        · show List.filter _ [f] = []
          rw [List.filter_cons, hno]; rfl
      rw [this, List.append_nil]
    · exact ⟨us, rendered_no fun g f vs w hn hg => h ⟨g, f, vs, w, hn, hg⟩, rfl⟩

/-! ## A step that both runs make -/

section
variable {R : React M} {render : M.Fn → Bool}

theorem names_eq {m : L.Match} {c d : Conf (Tree.form M)} (h : ConfBoth L F m c d) : names d = names c := by
  have layers {u b b'} (h : Pairs (LayerBoth L mem m u) b b') : (layerFns b').map (·.1) = (layerFns b).map (·.1) := by
    induction h with
    | nil => rfl
    | cons h _ ih => cases h with
      | function => exact congrArg (_ :: ·) ih
      | instr => exact ih
  cases h with
  | function _ _ _ hb => exact congrArg (_ :: ·) (layers hb)
  | instr _ _ hb => exact layers hb

theorem goesBack_names {e : End M.Value} {u : M.World} {b : List (Layer (Tree.form M))} {c : Conf (Tree.form M)} (h : goesBack P e u b = .next c) : names c = (layerFns b).map (·.1) := by
  rcases goesBack_fns h with h | ⟨f, p, rest, h, h'⟩
  · exact congrArg (List.map (·.1)) h
  · show (fns c).map (·.1) = _
    rw [h, h']; rfl

/-- The ticket of a call that begins, when one begins in the first run. -/
theorem ticket_asked {g : M.Going} {b b' : List (Layer (Tree.form M))} {l : List (M.World × List M.Fn)} {K : Caches M} {k : Named M}
    (hc : Counted L P R.component l ((layerFns b).map (·.1)) K k) (hb : running R.component b' = running R.component b) {f : M.Fn} {vs : List M.Value} {u w : M.World} {n : L.Match}
    (hg : M.step g = .calls f vs u) (hw : L.world n u w) :
    ∃ v hs tl, rendered R.component render (⟨.instr g, b⟩ : Conf (Tree.form M)) l = (v, hs ++ if render f then [f] else []) :: tl ∧ (∃ m, L.world m v (K.ticket R b' w).began) ∧
      (K.ticket R b' w).number = (asking P hs).length := by
  cases hr : running R.component b with
  | true =>
    obtain ⟨v, hs, tl, t, rfl, ht, hv, hn⟩ := hc.next (by rw [← hr, running_names (g := g)]; rfl)
    have : K.ticket R b' w = t := by simp only [Caches.ticket, hb, hr, ht]
    rw [this]
    exact ⟨v, hs, tl, rendered_running hg hr, hv, hn⟩
  | false =>
    have : K.ticket R b' w = ⟨w, 0⟩ := by simp only [Caches.ticket, hb, hr]
    rw [this]
    exact ⟨u, [], l, rendered_first hg (.inl hr), ⟨n, hw⟩, rfl⟩

theorem asked_last {l tl : List (M.World × List M.Fn)} {v : M.World} {hs : List M.Fn} {f : M.Fn} {t : Ticket M} (hr : render f = true) (ha : asks (P f) = true)
    (hl : l = (v, hs ++ if render f then [f] else []) :: tl) (hv : ∃ m, L.world m v t.began) (hn : t.number = (asking P hs).length) : Asked L P l f t := by
  subst hl
  refine ⟨_, List.mem_cons_self, hv, ?_⟩
  rw [asking_append, hr, hn]
  have : asking P (if true = true then [f] else []) = [f] := by
    show List.filter _ [f] = [f]
    rw [List.filter_cons, ha]; rfl
  rw [this]
  exact List.getElem?_concat_length

/-- The count goes on with a step of both runs. -/
theorem counted_step (hL : L.Lawful) (hF : F.Lawful) (hrender : ∀ f, asks (P f) = true → render f = true) {m : L.Match} {c d c' : Conf (Tree.form M)} (hc : ConfBoth L F m c d)
    (hs : step P c = .next c') {l : List (M.World × List M.Fn)} {K : Caches M} {k : Named M} (h : Counted L P R.component l (names c) K k) {κ : Cache M}
    (hempty : ∀ f p w b κ₀ κs, d = ⟨.function f p w, b⟩ → k.now = κ₀ :: κs → asks (P f) = false → κ₀ = .empty) :
    Counted L P R.component (rendered R.component render c l) (names c') (K.after R P κ d) (k.after κ d) := by
  have hnames := names_eq hc
  obtain ⟨Kn, Know, Kleft⟩ := K
  obtain ⟨know, kleft⟩ := k
  cases hc with
  | @function f p q u w b b' hp hw hu hb =>
    show Counted L P R.component l (names c') _ _
    have ht := turn_rel (both_agrees hL hF m u) hp
    obtain ⟨hnow, hleft, hnext⟩ := h
    simp only at hnow hleft hnext
    have hthese : Tickets L P l (f :: (layerFns b).map (·.1)) Know know := hnow
    clear hnow
    cases hthese with
    | @cons _ t κ₀ _ ts κs ha hnow =>
    generalize hx : turn p = x, hy : turn q = y at ht
    cases ht with
    | goes =>
      rw [step_goes hx] at hs; cases hs
      simp only [Caches.after, Named.after, hy]
      exact ⟨.cons ha hnow, hleft, hnext⟩
    | runs =>
      rw [step_runs hx] at hs; cases hs
      simp only [Caches.after, Named.after, hy]
      exact ⟨.cons ha hnow, hleft, hnext⟩
    | ends =>
      rw [step_ends hx] at hs
      simp only [Caches.after, Named.after, hy]
      rw [goesBack_names hs]
      refine ⟨hnow, fun t' κ' ht => ?_, fun hon => hnext (by
        obtain ⟨f', hf', hc⟩ := List.any_eq_true.1 hon
        exact List.any_eq_true.2 ⟨f', List.mem_cons_of_mem _ hf', hc⟩)⟩
      rcases ht with ht | ⟨rfl, rfl⟩
      · exact (hleft t' κ' ht).imp_right fun ⟨f', h₁, h₂⟩ => ⟨f', h₁, .inl h₂⟩
      · cases hask : asks (P f) with
        | true => exact .inr ⟨f, ha hask, .inr ⟨rfl, rfl⟩⟩
        | false => exact .inl (hempty f q w b' _ _ rfl rfl hask)
    | stops => rw [step_stops hx] at hs; cases hs
  | @instr g h' b b' hgo hu hb =>
    have hst := hL.step hgo
    simp only [step] at hs
    cases hg : M.step g with
    | next g' =>
      rw [hg] at hst hs
      generalize hq : M.step h' = y at hst
      cases hst with
      | next =>
        cases hs
        rw [rendered_no fun _ _ _ _ hn he => (by cases hn; rw [hg] at he; cases he)]
        simp only [Caches.after, Named.after, hq]
        exact h
    | needs => rw [hg] at hs; cases hs
    | stops => rw [hg] at hs; cases hs
    | ends e u =>
      rw [hg] at hst hs
      generalize hq : M.step h' = y at hst
      cases hst with
      | ends =>
        rw [rendered_no fun _ _ _ _ hn he => (by cases hn; rw [hg] at he; cases he), goesBack_names hs]
        simp only [Caches.after, Named.after, hq]
        exact h
    | calls f vs u =>
      rw [hg] at hst hs
      generalize hq : M.step h' = y at hst
      cases hst with
      | @calls n _ _ ws _ w _ _ hw _ =>
        cases hs
        have hrun : running R.component b' = running R.component b := by rw [running_names (g := h'), running_names (g := g), hnames]
        obtain ⟨v, hs, tl, hl, hv, hn⟩ := ticket_asked (R := R) (render := render) h hrun hg hw
        have hgrows : Grows P l (rendered R.component render (⟨.instr g, b⟩ : Conf (Tree.form M)) l) := rendered_grows
        simp only [Caches.after, Named.after, hq]
        refine ⟨.cons (fun ha => asked_last (hrender f ha) ha hl hv hn) (h.now.grows hgrows), fun t' κ' ht => (h.left t' κ' ht).imp_right fun ⟨f', h₁, h₂⟩ => ⟨f', h₁.grows hgrows, h₂⟩,
          fun _ => ⟨v, _, tl, _, hl, rfl, hv, ?_⟩⟩
        simp only [asking_append, List.length_append, hn]
        cases ha : asks (P f) with
        | true =>
          rw [hrender f ha]
          show _ + 1 = _ + (List.filter _ [f]).length
          rw [List.filter_cons, ha]; rfl
        | false =>
          have : asking P (if render f then [f] else []) = [] := by
            cases render f
            · rfl
            · show List.filter _ [f] = []
              rw [List.filter_cons, ha]; rfl
          rw [this]; rfl

/-! ## A call gets a cache of its own function -/

/-- What the count relies on: React renders when somebody asks, and in each render of a component the same calls come in the same order. -/
structure Counts (P : Program (Tree.form M)) (mem : Memory M) (R : React M) (render : M.Fn → Bool) (g : M.Going) : Prop where
  called : ∀ {x : Conf (Tree.form M) × Past mem} {l}, Renders P R.component render g x l → ∀ a ∈ l, a.2 ≠ [] → R.near a.1 a.1
  order : ∀ {x : Conf (Tree.form M) × Past mem} {l}, Renders P R.component render g x l → ∀ a ∈ l, ∀ b ∈ l, R.near a.1 b.1 → a.2 <+: b.2 ∨ b.2 <+: a.2

theorem asking_prefix {hs hs' : List M.Fn} (h : hs <+: hs') : asking P hs <+: asking P hs' := by
  obtain ⟨t, rfl⟩ := h
  rw [asking_append]; exact List.prefix_append _ _

variable (hnear : ∀ {m n u u' w w'}, L.world m u u' → L.world n w w' → (R.near u w ↔ R.near u' w'))
include hnear

theorem gives_named {g₀ : M.Going} (hcounts : Counts P mem R render g₀) {x : Conf (Tree.form M) × Past mem} {l : List (M.World × List M.Fn)} (hl : Renders P R.component render g₀ x l)
    {f f' : M.Fn} {t : Ticket M} {u : M.World} (h : Asked L P l f t) (h' : Asked L P l f' ⟨u, t.number⟩) (hn : R.near u t.began) : f' = f := by
  obtain ⟨a, ha, ⟨m, hm⟩, hfa⟩ := h
  obtain ⟨b, hb, ⟨n, hn'⟩, hfb⟩ := h'
  rcases hcounts.order hl b hb a ha ((hnear hn' hm).2 hn) with hp | hp
  · have := prefix_get (asking_prefix (P := P) hp) hfb
    rw [hfa] at this; cases this; rfl
  · have := prefix_get (asking_prefix (P := P) hp) hfa
    rw [show (asking P b.2)[t.number]? = _ from hfb] at this; cases this; rfl

theorem not_refused {g₀ : M.Going} (hcounts : Counts P mem R render g₀) {x : Conf (Tree.form M) × Past mem} {l : List (M.World × List M.Fn)} (hl : Renders P R.component render g₀ x l)
    {f : M.Fn} {t : Ticket M} (h : Asked L P l f t) : R.near t.began t.began := by
  obtain ⟨a, ha, ⟨m, hm⟩, hfa⟩ := h
  refine (hnear hm hm).1 (hcounts.called hl a ha fun e => ?_)
  rw [e] at hfa; cases hfa

end

end ReactCompiler.Blocks
