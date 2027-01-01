import ReactCompiler.Blocks.Laws
import ReactCompiler.Blocks.Parts

/-!
# The same code again

When a piece of a function runs in two worlds, and all that it looks at is the same in both, it does the same in both (`again`). What it makes is at other places, and what it gives is
the same up to these places.
-/

namespace ReactCompiler.Blocks

open Tree


variable {M : Meaning} {mem : Memory M} {F : Footing mem}

/-- The value of the second run for one of the first run. -/
def Moved (mem : Memory M) (s : mem.Ref → mem.Ref) (u : M.World) (v v' : M.Value) : Prop := v' = mem.onValue s v ∧ Only mem.onValue (mem.Has u) v

theorem moved_pairs {s : mem.Ref → mem.Ref} {u : M.World} {vs ws : List M.Value} :
    Pairs (Moved mem s u) vs ws ↔ ws = vs.map (mem.onValue s) ∧ ∀ v ∈ vs, Only mem.onValue (mem.Has u) v := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons h _ ih =>
      obtain ⟨rfl, hv⟩ := h
      obtain ⟨rfl, hs⟩ := ih
      refine ⟨rfl, fun v hv' => ?_⟩
      rcases List.mem_cons.1 hv' with rfl | h
      · exact hv
      · exact hs v h
  · rintro ⟨rfl, h⟩
    induction vs with
    | nil => exact .nil
    | cons v vs ih => exact .cons ⟨rfl, h v List.mem_cons_self⟩ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem moved_end {s : mem.Ref → mem.Ref} {u : M.World} {d e : End M.Value} : End.Alike (Moved mem s u) d e ↔ e = d.map (mem.onValue s) ∧ Only mem.onValue (mem.Has u) d.val := by
  constructor
  · intro h
    cases h with
    | value h => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    | thrown h => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    cases d with
    | value => exact .value ⟨rfl, h⟩
    | thrown => exact .thrown ⟨rfl, h⟩

theorem moved_agrees (hF : F.Lawful) {s : mem.Ref → mem.Ref} {u : M.World} (hs : Apart s (mem.Has u)) : Agrees (Moved mem s u) where
  answer a h := by obtain ⟨rfl, hv⟩ := moved_pairs.1 h; exact (hF.answer a hs hv).symm
  undefined := ⟨(hF.undefined s).symm, hF.undefined_only _⟩
  parts h := by obtain ⟨rfl, hv⟩ := h; rw [hF.parts]; exact moved_pairs.2 ⟨rfl, hF.parts_only hv⟩

theorem Moved.later {s s' : mem.Ref → mem.Ref} {u u' : M.World} (hh : ∀ r, mem.Has u r → mem.Has u' r) (hs : ∀ r, mem.Has u r → s' r = s r) {v v' : M.Value}
    (h : Moved mem s u v v') : Moved mem s' u' v v' := ⟨h.1.trans (h.2 _ _ fun r hr => (hs r hr).symm), h.2.mono hh⟩

theorem Maybe.mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {a : Option α} {b : Option β} (hab : Maybe R a b) : Maybe S a b := by
  cases hab with
  | none => exact .none
  | some hab => exact .some (h _ _ hab)

theorem NowRel.mono {R S : M.Value → M.Value → Prop} (h : ∀ a b, R a b → S a b) {now now' : Tree.Now M} (hn : NowRel R now now') : NowRel S now now' := by
  cases hn with
  | stmts => exact .stmts
  | value => exact .value
  | given hab => exact .given (hab.mono h)

theorem AtRel.mono {R S : M.Value → M.Value → Prop} (h : ∀ a b, R a b → S a b) {p q : At M} (hp : AtRel R p q) : AtRel S p q := by
  cases hp with
  | inside hn hv => exact .inside (hn.mono h) fun x hx => (hv x hx).mono h
  | ends he => exact .ends (he.mono h)
  | stops => exact .stops

/-! ## The states of the two runs -/

/-- What waits below in the first run and in the second one. `u` is the world of the first one. -/
inductive LayerMoved (F : Footing mem) (s : mem.Ref → mem.Ref) (u : M.World) : Layer (Tree.form M) → Layer (Tree.form M) → Prop where
  | function {f p q} (h : AtRel (Moved mem s u) p q) : LayerMoved F s u (.function f p) (.function f q)
  | instr {g h} (hw : F.waiting s g h) (hg : Only mem.onWaiting (mem.Has u) g) : LayerMoved F s u (.instr g) (.instr h)

inductive ConfMoved (F : Footing mem) (s : mem.Ref → mem.Ref) (V : mem.Ref → Prop) : Conf (Tree.form M) → Conf (Tree.form M) → Prop where
  | function {f p q u w b b'} (h : AtRel (Moved mem s u) p q) (hf : F.Fits s V u w) (hu : mem.Whole u) (hs : Places mem s u w) (hb : Pairs (LayerMoved F s u) b b') :
      ConfMoved F s V ⟨.function f p u, b⟩ ⟨.function f q w, b'⟩
  | instr {g h b b'} (hg : F.going s V g h) (hu : F.whole g) (hs : Places mem s (mem.world g) (mem.world h)) (hb : Pairs (LayerMoved F s (mem.world g)) b b') :
      ConfMoved F s V ⟨.instr g, b⟩ ⟨.instr h, b'⟩

/-- After a step that both made. -/
theorem _root_.ReactCompiler.Extends.places {s s' : mem.Ref → mem.Ref} {V : mem.Ref → Prop} {u u' w w' : M.World} (h : Extends s s' V u u' w w') (hs : Places mem s u w)
    (hw : ∀ r, mem.Has w r → mem.Has w' r) : Places mem s' u' w' := ⟨h.apart, fun r hr => by
  by_cases hr' : mem.Has u r
  · rw [h.same r hr']; exact hw _ (hs.there r hr')
  · exact (h.new r ⟨hr', hr⟩).2⟩

theorem LayerMoved.later (hF : F.Lawful) {s s' : mem.Ref → mem.Ref} {u u' : M.World} (hh : ∀ r, mem.Has u r → mem.Has u' r) (hs : ∀ r, mem.Has u r → s' r = s r)
    {b b' : List (Layer (Tree.form M))} (h : Pairs (LayerMoved F s u) b b') : Pairs (LayerMoved F s' u') b b' := by
  refine h.mono fun l l' hl => ?_
  cases hl with
  | function h => exact .function (h.mono fun _ _ => .later hh hs)
  | instr hw hg => exact .instr (hF.waiting_later hw hg hs) (hg.mono hh)

section
variable (hF : F.Lawful) {P : Program (Tree.form M)}
include hF

/-- Objects stay there. -/
theorem step_has {c c' : Conf (Tree.form M)} (h : step P c = .next c') {r : mem.Ref} (hr : mem.Has (c.world mem) r) : mem.Has (c'.world mem) r := by
  have back {e w b c'} (h : goesBack P e w b = .next c') : c'.world mem = w := by
    unfold goesBack at h
    split at h <;> cases h
    · rfl
    · exact hF.world_back _ _ _
  obtain ⟨now, b⟩ := c
  cases now with
  | function f p w =>
    simp only [step] at h
    split at h
    · cases h; exact hr
    · cases h; show mem.Has (mem.world _) r; rw [hF.world_start]; exact hr
    · rw [back h]; exact hr
    · cases h
  | instr g =>
    have has {p w} (hp : M.step g = p) (hw : p.world? mem = some w) : mem.Has w r := hF.step_has (by rw [hp]; exact hw) hr
    simp only [step] at h
    split at h
    · next hs => cases h; exact has hs rfl
    · cases h
    · next hs => cases h; exact has hs rfl
    · next hs => rw [back h]; exact has hs rfl
    · cases h

/-- What is below goes on alike in both. -/
theorem goesBack_moved {s : mem.Ref → mem.Ref} {V : mem.Ref → Prop} {u w : M.World} {b b' : List (Layer (Tree.form M))} (hb : Pairs (LayerMoved F s u) b b') {d : End M.Value}
    (hd : Only mem.onValue (mem.Has u) d.val) (hf : F.Fits s V u w) (hu : mem.Whole u) (hs : Places mem s u w) {c : Conf (Tree.form M)} (h : goesBack P d u b = .next c) :
    ∃ c', goesBack P (d.map (mem.onValue s)) w b' = .next c' ∧ ConfMoved F s V c c' := by
  cases hb with
  | nil => cases h
  | cons hl hb =>
    cases hl with
    | function hp => cases h; exact ⟨_, rfl, .function (after_rel (moved_agrees hF hs.apart) hp (moved_end.2 ⟨rfl, hd⟩)) hf hu hs hb⟩
    | @instr g g' hw hg =>
      cases h
      have e : mem.world (M.back g d u) = u := hF.world_back g d u
      have e' : mem.world (M.back g' (d.map (mem.onValue s)) w) = w := hF.world_back _ _ w
      exact ⟨_, rfl, .instr (hF.back hw hf hs hu hg hd) (hF.back_whole hg hu hd) (by rw [e, e']; exact hs) (by rw [e]; exact hb)⟩

omit hF in
theorem with_with {V : mem.Ref → Prop} {u₀ u u' : M.World} (h : ∀ r, mem.Has u₀ r → mem.Has u r) (h' : ∀ r, mem.Has u r → mem.Has u' r) :
    with_ mem (with_ mem V u₀ u) u u' = with_ mem V u₀ u' := by
  funext r
  refine propext ⟨?_, ?_⟩
  · rintro ((hv | hn) | hn)
    · exact .inl hv
    · exact .inr ⟨hn.1, h' r hn.2⟩
    · exact .inr ⟨fun hr => hn.1 (h r hr), hn.2⟩
  · rintro (hv | hn)
    · exact .inl (.inl hv)
    · by_cases hr : mem.Has u r
      · exact .inl (.inr ⟨hn.1, hr⟩)
      · exact .inr ⟨hr, hn.2⟩

/-- One step: where the first run goes on, the second one does, when the instruction looks at nothing else. -/
theorem step_moved {s : mem.Ref → mem.Ref} {V : mem.Ref → Prop} {c d c' : Conf (Tree.form M)} (hc : ConfMoved F s V c d) (h : step P c = .next c')
    (hsees : ∀ g, c.now = .instr g → F.sees V g) :
    ∃ d' s', step P d = .next d' ∧ Extends s s' V (c.world mem) (c'.world mem) (d.world mem) (d'.world mem) ∧ ConfMoved F s' (with_ mem V (c.world mem) (c'.world mem)) c' d' := by
  have same {u w : M.World} (hs : Apart s (mem.Has u)) : Extends s s V u u w w :=
    ⟨fun _ _ => rfl, fun _ h => absurd h.2 h.1, fun _ h => absurd h.2 h.1, hs, fun _ _ _ => rfl⟩
  have none_new (u : M.World) : with_ mem V u u = V := funext fun r => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩
  have world {c : Conf (Tree.form M)} {e w b} (h : goesBack P e w b = .next c) : c.world mem = w := by
    unfold goesBack at h
    split at h <;> cases h
    · rfl
    · exact hF.world_back _ _ _
  cases hc with
  | @function f p q u w b b' hp hf hu hs hb =>
    have ht := turn_rel (moved_agrees hF hs.apart) hp
    simp only [step] at h ⊢
    rw [show (Tree.form M).turn (P f) p = turn p from rfl] at h
    rw [show (Tree.form M).turn (P f) q = turn q from rfl]
    generalize turn p = x at h ht
    generalize turn q = y at ht ⊢
    cases ht with
    | goes hp' => cases h; exact ⟨_, s, rfl, same hs.apart, by show ConfMoved F s (with_ mem V u u) _ _; rw [none_new]; exact .function hp' hf hu hs hb⟩
    | @runs op vs ws hvs =>
      cases h
      obtain ⟨rfl, hv⟩ := moved_pairs.1 hvs
      have e : mem.world (M.start op vs u) = u := hF.world_start op vs u
      have e' : mem.world (M.start op (vs.map (mem.onValue s)) w) = w := hF.world_start op _ w
      refine ⟨_, s, rfl, ?_, ?_⟩
      · show Extends s s V u (mem.world _) w (mem.world _); rw [e, e']; exact same hs.apart
      · show ConfMoved F s (with_ mem V u (mem.world _)) _ _
        rw [e, none_new]
        exact .instr (hF.start op hf hs hu hv) (hF.start_whole hu hv) (by rw [e, e']; exact hs) (by rw [e]; exact .cons (.function hp) hb)
    | @ends d e he =>
      obtain ⟨rfl, hd⟩ := moved_end.1 he
      obtain ⟨d', hd', hm⟩ := goesBack_moved hF hb hd hf hu hs h
      refine ⟨d', s, hd', ?_, ?_⟩
      · rw [world h, world hd']; exact same hs.apart
      · rw [world h]; show ConfMoved F s (with_ mem V u u) _ _; rw [none_new]; exact hm
    | stops => cases h
  | @instr g g' b b' hg hu hs hb =>
    have hst := hF.step hg (hsees g rfl) hu hs
    simp only [step] at h ⊢
    have has {p w} (hp : M.step g = p) (hw : p.world? mem = some w) (r : mem.Ref) (hr : mem.Has (mem.world g) r) : mem.Has w r := hF.step_has (by rw [hp]; exact hw) hr
    cases hn : M.step g with
    | next g₁ =>
      rw [hn] at h hst
      cases h
      have has' := fun {w} (hw : (M.step g').world? mem = some w) r => hF.step_has (r := r) hw
      generalize M.step g' = y at hst has' ⊢
      cases hst with
      | @next s' _ h₁ he hg' => exact ⟨_, s', rfl, he, .instr hg' (hF.next_whole hu hn) (he.places hs (has' rfl)) (LayerMoved.later hF (has hn rfl) he.same hb)⟩
    | needs k => rw [hn] at h; cases h
    | calls f vs u =>
      rw [hn] at h hst
      cases h
      have has' := fun {w} (hw : (M.step g').world? mem = some w) r => hF.step_has (r := r) hw
      generalize M.step g' = y at hst has' ⊢
      cases hst with
      | @calls s' _ _ _ w he hf hw =>
        obtain ⟨hwu, hvs, hwg⟩ := hF.calls_whole hu hn
        refine ⟨_, s', rfl, he, .function (.stmts ?_) hf hwu (he.places hs (has' rfl)) (.cons (.instr hw hwg) (LayerMoved.later hF (has hn rfl) he.same hb))⟩
        exact VarsRel.setAll _ (fun _ _ => .none) (moved_pairs.2 ⟨rfl, hvs⟩)
    | ends e u =>
      rw [hn] at h hst
      have has' := fun {w} (hw : (M.step g').world? mem = some w) r => hF.step_has (r := r) hw
      generalize M.step g' = y at hst has' ⊢
      cases hst with
      | @ends s' _ _ w he hf =>
        obtain ⟨hwu, hd⟩ := hF.ends_whole hu hn
        obtain ⟨d', hd', hm⟩ := goesBack_moved hF (LayerMoved.later hF (has hn rfl) he.same hb) hd hf hwu (he.places hs (has' rfl)) h
        refine ⟨d', s', hd', ?_, ?_⟩
        · rw [world h, world hd']; exact he
        · rw [world h]; exact hm
    | stops => rw [hn] at h; cases h

/-! ## The whole run -/

omit hF in
theorem steps_snoc {n : Nat} {c c'' : Conf (Tree.form M)} : Steps P (n + 1) c c'' ↔ ∃ c', Steps P n c c' ∧ step P c' = .next c'' := by
  constructor
  · intro h
    induction n generalizing c with
    | zero => cases h with | succ h hr => cases hr; exact ⟨c, .zero, h⟩
    | succ n ih =>
      cases h with
      | succ h hr =>
        obtain ⟨c', hc, hs⟩ := ih hr
        exact ⟨c', .succ h hc, hs⟩
  · rintro ⟨c', h, hs⟩
    induction h with
    | zero => exact .succ hs .zero
    | succ h _ ih => exact .succ h (ih hs)

theorem steps_has {n : Nat} {c c' : Conf (Tree.form M)} (h : Steps P n c c') {r : mem.Ref} (hr : mem.Has (c.world mem) r) : mem.Has (c'.world mem) r := by
  induction h with
  | zero => exact hr
  | succ h _ ih => exact ih (step_has hF h hr)

omit hF in
/-- One step after another. -/
theorem _root_.ReactCompiler.Extends.trans {s s' s'' : mem.Ref → mem.Ref} {V : mem.Ref → Prop} {u u' u'' w w' w'' : M.World} (hv : ∀ r, V r → mem.Has u r)
    (hu : ∀ r, mem.Has u r → mem.Has u' r) (hu' : ∀ r, mem.Has u' r → mem.Has u'' r) (hw : ∀ r, mem.Has w r → mem.Has w' r) (hw' : ∀ r, mem.Has w' r → mem.Has w'' r)
    (h : Extends s s' V u u' w w') (h' : Extends s' s'' (with_ mem V u u') u' u'' w' w'') : Extends s s'' V u u'' w w'' where
  same r hr := (h'.same r (hu r hr)).trans (h.same r hr)
  new r hr := by
    by_cases hr' : mem.Has u' r
    · rw [h'.same r hr']
      have := h.new r ⟨hr.1, hr'⟩
      exact ⟨this.1, hw' _ this.2⟩
    · have := h'.new r ⟨hr', hr.2⟩
      exact ⟨fun h => this.1 (hw _ h), this.2⟩
  all r hr := by
    by_cases hr' : mem.Has w' r
    · obtain ⟨t, ht, rfl⟩ := h.all r ⟨hr.1, hr'⟩
      exact ⟨t, ⟨ht.1, hu' t ht.2⟩, h'.same t ht.2⟩
    · obtain ⟨t, ht, rfl⟩ := h'.all r ⟨hr', hr.2⟩
      exact ⟨t, ⟨fun h => ht.1 (hu t h), ht.2⟩, rfl⟩
  apart := h'.apart
  still r hr hs := by
    refine (h'.still r (hw r hr) ?_).trans (h.still r hr hs)
    rintro t (ht | ht) e
    · exact hs t ht ((h.same t (hv t ht)).symm.trans e)
    · exact (h.new t ht).1 (e ▸ hr)

/-- When the same code runs in two worlds that are the same as far as it looks, it goes the same way in both. `V` are the objects that it looks at, beside its own. -/
theorem again {s : mem.Ref → mem.Ref} {V : mem.Ref → Prop} {c d : Conf (Tree.form M)} (hc : ConfMoved F s V c d) (hv : ∀ r, V r → mem.Has (c.world mem) r) {n : Nat} :
    ∀ {c' : Conf (Tree.form M)}, Steps P n c c' →
    (∀ k c₁ g, k < n → Steps P k c c₁ → c₁.now = .instr g → F.sees (with_ mem V (c.world mem) (c₁.world mem)) g) →
    ∃ d' s', Steps P n d d' ∧ Extends s s' V (c.world mem) (c'.world mem) (d.world mem) (d'.world mem) ∧ ConfMoved F s' (with_ mem V (c.world mem) (c'.world mem)) c' d' := by
  induction n with
  | zero =>
    intro c' h _
    cases h
    have hs : Apart s (mem.Has (c.world mem)) := by cases hc <;> exact Places.apart (by assumption)
    refine ⟨d, s, .zero, ⟨fun _ _ => rfl, fun _ h => absurd h.2 h.1, fun _ h => absurd h.2 h.1, hs, fun _ _ _ => rfl⟩, ?_⟩
    rw [show with_ mem V (c.world mem) (c.world mem) = V from funext fun r => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩]
    exact hc
  | succ n ih =>
    intro c'' h hsees
    obtain ⟨c', hr, h⟩ := steps_snoc.1 h
    obtain ⟨d', s', hd, he, hm⟩ := ih hr fun k c₁ g hk => hsees k c₁ g (by omega)
    obtain ⟨d'', s'', hd', he', hm'⟩ := step_moved hF hm h fun g hg => hsees n c' g (by omega) hr hg
    have h₁ := fun r => steps_has hF hr (r := r)
    have h₂ := fun r => step_has hF h (r := r)
    rw [with_with h₁ h₂] at hm'
    exact ⟨d'', s'', steps_snoc.2 ⟨d', hd, hd'⟩, he.trans hv h₁ h₂ (fun r => steps_has hF hd) (fun r => step_has hF hd') he', hm'⟩

end

end ReactCompiler.Blocks
