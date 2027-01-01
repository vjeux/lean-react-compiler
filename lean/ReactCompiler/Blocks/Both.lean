import ReactCompiler.Blocks.Beside

/-!
# Steps that both runs make

When a run that remembers makes a step of the program, the run of the source beside it makes the same one (`beside_step`). At the end of a block the one puts an entry into its cache,
and for the other that is one more run of the block that is known.
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning} {L : Likeness M} {mem : Memory M} {F : Footing mem} {P : Program (Tree.form M)} {near : M.World → M.World → Prop} {g₀ : M.Going}

/-- Two places that are alike have the same code. -/
theorem AtRel.code {R : M.Value → M.Value → Prop} {ss : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {v : Vars M} {q : At M}
    (h : AtRel R (.inside (.stmts ss) around v) q) : ∃ w, q = .inside (.stmts ss) around w ∧ VarsRel R (stmtsReads ss ++ framesReads around) v w := by
  cases h with
  | inside hn h => cases hn with | stmts => exact ⟨_, rfl, h⟩

/-- The same from the other side. -/
theorem AtRel.code' {R : M.Value → M.Value → Prop} {ss : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {w : Vars M} {p : At M}
    (h : AtRel R p (.inside (.stmts ss) around w)) : ∃ v, p = .inside (.stmts ss) around v ∧ VarsRel R (stmtsReads ss ++ framesReads around) v w := by
  cases h with
  | inside hn h => cases hn with | stmts => exact ⟨_, rfl, h⟩

theorem AtRel.leaves {R : M.Value → M.Value → Prop} {p q : At M} (h : AtRel R p q) (hp : leaves p = none) : leaves q = none := by
  cases h with
  | @inside now now' around v w hn h =>
    cases hn with
    | value | given => rfl
    | @stmts ss => cases ss with
      | cons => rfl
      | nil => cases around with
        | nil => rfl
        | cons f around => cases f <;> first | rfl | cases hp
  | ends | stops => rfl

theorem leaves_eq {p : At M} {s : Scope M.Ask} {v : Vars M} (h : leaves p = some (s, v)) : ∃ around, p = .inside (.stmts []) (.scope s :: around) v := by
  cases p with
  | ends | stops => cases h
  | inside now around v' =>
    cases now with
    | value | given => cases h
    | stmts ss => cases ss with
      | cons => cases h
      | nil => cases around with
        | nil => cases h
        | cons f around => cases f <;> first
          | (cases h; done)
          | (cases h; exact ⟨around, rfl⟩)

/-- At the end of a block the function goes on. -/
theorem done_scope {v : Vars M} {s : Scope M.Ask} {rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {e : End M.Value} : done v (frames s rest around) ≠ .ends e := by
  intro h
  simp only [frames, done] at h
  split at h
  · cases h
  · unfold choose at h; split at h <;> cases h

/-- A block has a number of its own. -/
theorem other_id {f : M.Fn} (hP : Setup L mem P near) {s : Scope M.Ask} {body : List (Stmt M.Op M.Ask)} {bs : List (Scope M.Ask × List (Stmt M.Op M.Ask))}
    (h : ((s, body) :: bs).Sublist (stmtsBlocks (P f).body)) : ∀ b ∈ bs, b.1.id ≠ s.id := by
  have := (h.map (·.1.id)).nodup (hP.ids f)
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
  exact fun b hb e => this.1 b hb e

/-- What stands for another object is not changed by a step that comes next. -/
theorem common_leaves {x : Track mem} {m : L.Match} {b : Conf (Tree.form M) × Caches M} (h : Common L F P near g₀ x m b) {y : Track mem} (hl : Later P x y) :
    x.1.2.Leaves x.1.1 y.1.1 := fun t ht => by
  obtain ⟨r, hr, hn⟩ := h.kept t ht
  exact ((h.runs r hr).new t hn).2 y hl

section
variable (hL : L.Lawful) (hF : F.Lawful) (hP : Setup L mem P near) (hfine : Fine P F near g₀)
include hL hF hP hfine

omit hL hP in
/-- A block that has come to its end is one that is known from then on. -/
theorem ran_ok {f : M.Fn} {s : Scope M.Ask} {body rest : List (Stmt M.Op M.Ask)} {around : List (Frame M.Op M.Ask)} {vars v : Vars M} {w u : M.World}
    {b : List (Layer (Tree.form M))} {o₀ o : Past mem} {ℓ : List (Ran M)} {c : Call mem} {cs : List (Call mem)} {n : Nat}
    (reach : Later P (first mem g₀) ((begins f s body rest around vars w b, o₀), ℓ)) (hc : o₀.calls = c :: cs) (hs : Steps P n (bodyStart f body vars w) (bodyEnd f v u))
    (hg : Goes mem P (n + 1) (begins f s body rest around vars w b, o₀) (ends f s rest around v u b, o)) (hcode : (s, body) ∈ stmtsBlocks (P f).body) (hwhole : mem.Whole w)
    (honly : ∀ y ∈ blockReads s body, ∀ v, vars y = some v → Only mem.onValue (mem.Has w) v) :
    RunOK P F ((ends f s rest around v u b, o), ℓ ++ [⟨f, s, body, c.began, vars, w, v, u⟩]) ⟨f, s, body, c.began, vars, w, v, u⟩ where
  code := hcode
  runs := ⟨n, hs⟩
  sees hk hg' := by
    refine hF.sees_more (fun t ht => ht.imp_left fun ht => ?_) (hfine.sees reach hk hg')
    have hl : Later P ((begins f s body rest around vars w b, o₀), ℓ) ((ends f s rest around v u b, o), ℓ ++ [⟨f, s, body, c.began, vars, w, v, u⟩]) := .more .here (.block hc hs hg)
    exact ⟨ht.1, ht.2 _ hl, ht.2.later P hl⟩
  whole := hwhole
  only := honly
  new t ht := ⟨rfl, (hfine.made reach hc hs hg).1 t ht⟩
  has _ ht := ht
  deps := (hfine.code reach).1

theorem beside_step {x : Track mem} {m : L.Match} {d d' : Conf (Tree.form M)} {k : Caches M} {κ : Cache M} (h : Beside L F P near g₀ x m (d, k)) (hg : k.Gives near d κ)
    (hd : step P d = .next d') : (∃ x' n, (reusing mem P).next x.1 x'.1 ∧ Beside L F P near g₀ x' n (d', k.after κ d)) ∨ step P x.1.1 = .stopped := by
  obtain ⟨⟨c, o⟩, ℓ⟩ := x
  obtain ⟨hc, hw⟩ := h
  have hst := step_both hL hF (P := P) hc.conf
  simp only at hst ⊢
  rw [hd] at hst
  cases hst with
  | stops hs => exact .inr hs
  | @next c' _ n hs hn hc' =>
    refine .inl ?_
    have hl : Later P ((c, o), ℓ) ((c', o.after P c), ℓ) := .more .here (.step hs)
    have hnext : (reusing mem P).next (c, o) (c', o.after P c) := ⟨(c, o), .nothing, hs, common_leaves hc hl, rfl⟩
    have hkept : ∀ t, (o.after P c).kept t → ∃ r ∈ ℓ, r.New mem t := fun t ht => hc.kept t (by rw [Past.kept_after] at ht; exact ht)
    have hruns : ∀ r ∈ ℓ, RunOK P F ((c', o.after P c), ℓ) r := fun r hr => (hc.runs r hr).later hF hl
    obtain ⟨now, b⟩ := c
    have hconf := hc.conf
    cases now with
    | instr g =>
      cases hconf with
      | @instr _ g' _ b' hgo hu hb =>
        obtain ⟨hcalls, hleft⟩ := calls_instr hL hF hP hc.conf hs hd hn hc' hg hc.calls hc.left
        refine ⟨((c', o.after P ⟨.instr g, b⟩), ℓ), n, hnext, ⟨hc.reach.trans P hl, hruns, hc.order, hc', hcalls, hleft, hkept⟩, ?_⟩
        rcases hw with hw | hw
        · exact .inl (outside_step hw hc.calls.code hs fun _ _ _ _ _ _ _ e => by cases e)
        · exact (inBlock_step hP hfine hw hs).symm
    | function f p u =>
      cases hconf with
      | @function _ _ q _ w _ b' hp hwr hu hb =>
      by_cases hbegin : ∃ s body rest around v, p = .inside (.stmts (.scope s body :: rest)) around v
      · -- a block begins
        obtain ⟨s, body, rest, around, v, rfl⟩ := hbegin
        have hout : Outside ⟨.function f (.inside (.stmts (.scope s body :: rest)) around v) u, b⟩ := hw.resolve_right fun hw => hw.top.1 s body rest around v rfl
        obtain ⟨w', rfl, hvars⟩ := hp.code
        cases hs
        obtain ⟨calls, made, kept⟩ := o
        obtain ⟨now, left⟩ := k
        have hcalls := hc.calls
        have hleft := hc.left
        simp only at hcalls hleft
        cases hcalls with
        | @cons _ c₀ uκ D _ cs κs hk hks =>
        have hcode := hk.code
        have hfl : ((stmtsBlocks body).isEmpty = true ∧ stmtsFlat body = true) ∧ stmtsFlat rest = true := by
          have := hcode.2.1
          simpa only [nowFlat, stmtsFlat, stmtFlat, Bool.and_eq_true] using this
        have hnil : stmtsBlocks body = [] := List.isEmpty_iff.1 hfl.1.1
        have hsub : ((s, body) :: (stmtsBlocks rest ++ framesBlocks around)).Sublist (stmtsBlocks (P f).body) := by
          have := hcode.1
          simpa only [blocksAt, codeBlocks, nowBlocks, stmtsBlocks, stmtBlocks, hnil, List.cons_append, List.nil_append] using this
        have has := fun t (ht : mem.Has u t) => ht
        have hblocks : blocksAt (.inside (.stmts body) (.scope s :: .stmts rest :: around) v) = stmtsBlocks rest ++ framesBlocks around := by
          simp only [blocksAt, codeBlocks, nowBlocks, framesBlocks, frameBlocks, hnil, List.nil_append]
        have hplace : CallOK L mem P near ℓ made u m (f, .inside (.stmts body) (.scope s :: .stmts rest :: around) v) c₀ uκ D := by
          refine hk.place ⟨by rw [hblocks]; exact (List.sublist_cons_self _ _).trans hsub, hfl.1.2, framesFlat_cons.2 ⟨rfl, framesFlat_cons.2 ⟨hfl.2, hcode.2.2⟩⟩⟩ ?_
          rw [hblocks]
          simp only [blocksAt, codeBlocks, nowBlocks, stmtsBlocks, stmtBlocks, hnil, List.cons_append, List.nil_append]
          exact List.sublist_cons_self _ _
        refine ⟨((_, _), ℓ), n, hnext, ⟨hc.reach.trans P hl, hruns, hc.order, hc', ?_, ?_, hkept⟩, .inr ?_⟩
        · exact .cons (hplace.later hL (fun _ h => h) (fun _ _ h => h) has hn) (hks.later hL (fun _ h => h) (fun _ _ h => h) has hn)
        · exact hleft.later hL (fun _ h => h) (fun _ _ h => h) hn
        · refine .mk (rest := rest) (around := around) (vars := v) (w := u) hc.reach rfl hc.runs .zero (.next rfl .here) (.self (around := []) (.body hfl.1.2 hnil _)) ?_ hsub ⟨hfl.2, hcode.2.2⟩
            (hout (f, _) List.mem_cons_self) ?_ hu ?_ hk.has (fun r hr => (hc.runs r hr).has) ⟨[], rfl, rfl⟩
          · intro fp hfp
            rcases List.mem_cons.1 hfp with rfl | hfp
            · exact ⟨by show stmtsBlocks body ++ [] = []; rw [hnil]; rfl, rfl, hfl.1.2, rfl⟩
            · cases hfp
          · exact fun fp hfp => ⟨hout fp (List.mem_cons_of_mem _ hfp), hks.code fp hfp⟩
          · intro y hy val hval
            have := hvars y (by simp only [stmtsReads, stmtReads, List.mem_append]; exact .inl (.inl (List.mem_append.1 hy)))
            rw [hval] at this
            generalize w' y = z at this
            cases this with
            | some h => exact h.2
      · by_cases hend : ∃ s v, leaves p = some (s, v)
        · -- a block has come to its end
          obtain ⟨s, v, hleaves⟩ := hend
          rcases hw with hw | hw
          · obtain ⟨around, rfl⟩ := leaves_eq hleaves
            have := hw (f, _) List.mem_cons_self
            cases this
          · obtain ⟨body, rest, around, vars, w₀, o₀, c₀, cs, j, rfl, reach, hcalls₀, hruns₀, hsteps, hgoes, hsub, hflat, hopen, hbelow, hwhole, honly, hhas, holder, hocalls⟩ :=
              hw.top.2 s v hleaves
            let r : Ran M := ⟨f, s, body, c₀.began, vars, w₀, v, u⟩
            have hl₁ : Later P ((begins f s body rest around vars w₀ b, o₀), ℓ) ((ends f s rest around v u b, o), ℓ ++ [r]) := .more .here (.block hcalls₀ hsteps hgoes)
            have hl₂ : Later P ((ends f s rest around v u b, o), ℓ ++ [r]) ((c', o.after P (ends f s rest around v u b)), ℓ ++ [r]) := .more .here (.step hs)
            have hran := ran_ok hF hfine reach hcalls₀ hsteps hgoes (hsub.subset List.mem_cons_self) hwhole honly
            have hmem : ∀ r' ∈ ℓ, r' ∈ ℓ ++ [r] := fun _ h => List.mem_append_left _ h
            obtain ⟨w', rfl, hvars⟩ := hp.code
            have ht := done_rel (both_agrees hL hF m u) (frames s rest around) hvars
            generalize hx : done v (frames s rest around) = x, hy : done w' (frames s rest around) = y at ht
            have hturnx : turn (.inside (.stmts []) (frames s rest around) v) = x := hx
            have hturny : turn (.inside (.stmts []) (frames s rest around) w') = y := hy
            cases ht with
            | runs => exact absurd hx (done_runs _)
            | ends => exact absurd hx done_scope
            | stops => rw [step_stops hturnx] at hs; cases hs
            | @goes p' q' hpq =>
            rw [step_goes hturnx] at hs; cases hs
            rw [step_goes hturny] at hd; cases hd
            have hafter : o.after P ⟨.function f (.inside (.stmts []) (frames s rest around) v) u, b⟩ = o := by
              simp only [Past.after, show (Tree.form M).turn (P f) (.inside (.stmts []) (frames s rest around) v) = _ from hturnx]
            rw [hafter] at hnext hkept
            rw [show o.after P (ends f s rest around v u b) = o from hafter] at hl₂
            obtain ⟨calls, made, kept⟩ := o
            obtain ⟨now, left⟩ := k
            simp only at hocalls
            subst hocalls
            have hcalls := hc.calls
            have hleft := hc.left
            simp only at hcalls hleft
            cases hcalls with
            | @cons _ _ uκ D _ _ κs hk hks =>
            obtain ⟨u₀, κ₀⟩ := uκ
            have has := fun t (ht : mem.Has u t) => ht
            have hcache : Caches.after κ ⟨(u₀, κ₀) :: κs, left⟩ ⟨.function f (.inside (.stmts []) (frames s rest around) w') w, b'⟩ =
                ⟨(u₀, κ₀.after (.inside (.stmts []) (frames s rest around) w')) :: κs, left⟩ := by simp only [Caches.after, hturny]
            rw [hcache]
            refine ⟨((_, _), ℓ ++ [r]), n, hnext, ⟨(reach.trans P hl₁).trans P hl₂, fun r' hr' => ?_, ?_, hc', ?_, ?_, fun t ht => ?_⟩, .inl ?_⟩
            · refine RunOK.later hF ?_ hl₂
              rcases List.mem_append.1 hr' with hr' | hr'
              · exact (hruns₀ r' hr').later hF hl₁
              · cases List.mem_singleton.1 hr'; exact hran
            · refine List.pairwise_append.2 ⟨hc.order, List.pairwise_singleton _ _, fun r' hr' r'' hr'' => ?_⟩
              cases List.mem_singleton.1 hr''
              exact holder r' hr'
            · have hk := hk.later hL (ℓ' := ℓ ++ [r]) (made' := made) hmem (fun _ _ h => h) has hn
              have hturn := hk.code.turn (p' := p') hx fun _ _ _ _ _ e => by cases e
              have hk := hk.place hturn.1 hturn.2.1
              refine .cons (D := fun i => D i ∨ i = s.id) ⟨hk.code, fun b hb h => ?_, fun t ht => ?_, fun i e he => ?_, hk.began, hk.has⟩ (hks.later hL hmem (fun _ _ h => h) has hn)
              · rcases h with h | h
                · exact hk.begun b hb h
                · exact other_id hP hsub b (by have := hturn.2.1.subset hb; exact this) h
              · obtain ⟨r', hr', h₁, h₂, h₃⟩ := hk.reused t ht; exact ⟨r', hr', h₁, .inl h₂, h₃⟩
              · have old (he : κ₀ i = some e) : ∃ r' ∈ ℓ ++ [r], EntryOK L n r' e ∧ r'.f = f ∧ r'.scope.id = i ∧ (near r'.call c₀.began ∨ r'.call = c₀.began) ∧
                    ((∀ t, r'.New mem t → made f t) ∨ (D i ∨ i = s.id) ∧ ∀ t, mem.Has c₀.began t → mem.Has r'.world t) := by
                  obtain ⟨r', hr', h₁, h₂, h₃, h₄, h₅⟩ := hk.entries i e he
                  exact ⟨r', hr', h₁, h₂, h₃, h₄, h₅.imp_right fun h => ⟨.inl h.1, h.2⟩⟩
                have he : (match dependencies s w' with
                  | some deps => κ₀.set s.id ⟨deps, (outputs s).map w'⟩
                  | none => κ₀) i = some e := he
                cases hdeps : dependencies s w' with
                | some deps =>
                  rw [hdeps] at he
                  simp only at he
                  by_cases hi : i = s.id
                  · subst hi
                    rw [show Cache.set κ₀ s.id ⟨deps, (outputs s).map w'⟩ s.id = some ⟨deps, (outputs s).map w'⟩ from ite_eq_left rfl] at he
                    cases he
                    refine ⟨r, List.mem_append_right _ (List.mem_singleton_self _), ⟨w', hdeps, rfl, fun y hy => ?_⟩, rfl, rfl, .inr rfl, .inr ⟨.inr rfl, hhas⟩⟩
                    refine (hvars y ?_).mono fun _ _ h => hL.value_later hn h.1
                    simp only [stmtsReads, frames, framesReads, frameReads, List.nil_append, List.mem_append]
                    exact .inl hy
                  · rw [show Cache.set κ₀ s.id ⟨deps, (outputs s).map w'⟩ i = κ₀ i from ite_eq_right hi] at he
                    exact old he
                | none => rw [hdeps] at he; exact old he
            · exact hleft.later hL hmem (fun _ _ h => h) hn
            · obtain ⟨r', hr', h⟩ := hkept t ht; exact ⟨r', hmem r' hr', h⟩
            · exact left_outside hflat hopen hbelow (.goes (.done hx))
        · have hnone : leaves p = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨s, v⟩ h => hend ⟨s, v, h⟩
          have hb₁ : ∀ s body rest around v, p ≠ .inside (.stmts (.scope s body :: rest)) around v := fun s body rest around v h => hbegin ⟨s, body, rest, around, v, h⟩
          obtain ⟨hcalls, hleft⟩ := calls_function hL hF hc.conf hs hd hn hc' (κ := κ) hc.calls hc.left (AtRel.leaves hp hnone) hb₁ fun r hr => (hc.runs r hr).has
          refine ⟨((c', o.after P ⟨.function f p u, b⟩), ℓ), n, hnext, ⟨hc.reach.trans P hl, hruns, hc.order, hc', hcalls, hleft, hkept⟩, ?_⟩
          rcases hw with hw | hw
          · exact .inl (outside_step hw hc.calls.code hs fun f' w' s body rest around v e => by cases e; exact hb₁ s body rest around v rfl)
          · exact (inBlock_step hP hfine hw hs).symm

end

end ReactCompiler.Blocks
