import Facts.Ending
import ReactCompiler.Code.Begins
import ReactCompiler.Code.Goes
import ReactCompiler.Safe

/-!
# That nobody can tell two worlds apart

Two worlds are alike when one leads to the other in some steps, and each step puts the objects elsewhere and adds or takes away what nobody can get to (`Chain`). What the instructions do
with two such worlds is alike again (`likeness_lawful`). Behind it is lean-web-facts' theorem that every step of the machine is the same wherever the objects are (`Facts.step_goes`).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

/-! ## The parts of a step -/

section
variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem listed_moves (h : Fills M F R) (hR : R σ τ) (vs : List (Value M)) : (listed (vs.map F.val) τ).1 = F.val (listed vs σ).1 ∧ R (listed vs σ).2 (listed (vs.map F.val) τ).2 := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  exact ⟨by simp only [listed, hr, Filling.val], by simp only [listed, hr]; exact h.setElems _ vs (h.alloc n%"List" [] hR) (h.alloc_alone n%"List" [] hR)⟩

theorem made_moves (h : Fills M F R) (hF : F.Pure) : ∀ (as : List (Value M)) {σ τ : M.Store}, R σ τ →
    (made (as.map F.val) τ).1 = (made as σ).1.map F.val ∧ R (made as σ).2 (made (as.map F.val) τ).2
  | [], _, _, hR => ⟨rfl, hR⟩
  | v :: as, σ, τ, hR => by
    have one {v : Value M} (hv : ∀ vs, v ≠ .rest vs) (hw : ∀ vs, F.val v ≠ .rest vs) :
        (made ((v :: as).map F.val) τ).1 = (made (v :: as) σ).1.map F.val ∧ R (made (v :: as) σ).2 (made ((v :: as).map F.val) τ).2 := by
      have := made_moves h hF as hR
      have e (w : Value M) (hw : ∀ vs, w ≠ .rest vs) (bs : List (Value M)) (σ : M.Store) : made (w :: bs) σ = (w :: (made bs σ).1, (made bs σ).2) := by
        cases w <;> first | rfl | exact absurd rfl (hw _)
      rw [List.map_cons, e _ hw, e _ hv]
      exact ⟨by rw [this.1]; rfl, this.2⟩
    cases v with
    | rest vs =>
      have hl := listed_moves h hR vs
      have := made_moves h hF as hl.2
      have e : made ((.rest vs :: as : List (Value M)).map F.val) τ = ((listed (vs.map F.val) τ).1 :: (made (as.map F.val) (listed (vs.map F.val) τ).2).1, (made (as.map F.val) (listed (vs.map F.val) τ).2).2) := by
        simp only [List.map_cons, Filling.val, F.vals_eq, made]
      rw [e]
      exact ⟨by simp only [made, List.map_cons, this.1, hl.1], this.2⟩
    | sym r => exact one (fun _ h => by cases h) fun _ h => by rw [F.val_sym (hF.unknown r)] at h; cases h
    | real x => exact one (fun _ h => by cases h) fun _ h => by rw [F.val_real (pure_behind hF x)] at h; cases h
    | _ => exact one (fun _ h => by cases h) fun _ h => by cases h

theorem activation_moves (P : Machine.Program) (alg : AlgId) (args : List (Value M)) (d : Nat) : activation P alg (args.map F.val) d = (activation P alg args d).map F.frame := by
  unfold activation
  cases P.def? alg with
  | none => rfl
  | some q => cases q with
    | host => rfl
    | proc q =>
      simp only [List.length_map, initialLocals_eq]
      cases q.params.all isRequired && Nat.beq q.params.length args.length <;> rfl

/-! ## How it goes on -/

def Called.on (F : Filling M.toSorts) (c : Called M) : Called M := { c with captured := c.captured.map F.val }

theorem called_moves (hF : F.Pure) (v : Value M) : called? (F.val v) = (called? v).map (Called.on F) := by
  cases v with
  | sym r => rw [F.val_sym (hF.unknown r)]; rfl
  | real x => rw [F.val_real (pure_behind hF x)]; rfl
  | closure a vs =>
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, vs⟩⟩⟩
    · rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
      | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
      | math x => cases x with | int n => cases n <;> rfl | _ => rfl
      | _ => rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
      | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
      | math x => cases x with
        | int n => cases n with
          | ofNat n => cases y with
            | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
            | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
            | math y => cases y with | int m => cases m <;> rfl | _ => rfl
            | _ => rfl
          | negSucc => rfl
        | _ => rfl
      | _ => rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
      | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
      | math x => cases x with
        | int n => cases n with
          | ofNat n => cases y with
            | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
            | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
            | math y => cases y with
              | int m => cases m with
                | ofNat m => cases z with
                  | sym r => simp only [Filling.val, Filling.vals, hF.unknown r]; rfl
                  | real x => simp only [Filling.val, Filling.vals, pure_behind hF x]; rfl
                  | bool b =>
                    simp only [Filling.val, Filling.vals, called?, F.vals_eq]
                    split <;> rfl
                  | _ => rfl
                | negSucc => rfl
              | _ => rfl
            | _ => rfl
          | negSucc => rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

theorem functionOf_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : functionOf τ (F.val v) = (functionOf σ v).map (Called.on F) := by
  cases v with
  | sym r => rw [F.val_sym (hF.unknown r)]; rfl
  | real x => rw [F.val_real (pure_behind hF x)]; rfl
  | obj r => simp only [Filling.val, functionOf, h.field r n%"ECMAScriptCode" hR (F.hidden_none (hF.secret r) _), called_moves hF]
  | _ => rfl

theorem isOdd_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : isOdd τ (F.val v) = isOdd σ v := by
  cases v with
  | sym r => rw [F.val_sym (hF.unknown r)]; rfl
  | real x => rw [F.val_real (pure_behind hF x)]; rfl
  | obj r => simp only [notSecret, Filling.val, isOdd, h.said r _ hR, isThere_eq]
  | _ => rfl

theorem anyOdd_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (vs : List (Value M)) : (vs.map F.val).any (isOdd τ) = vs.any (isOdd σ) := by
  rw [List.any_map]; exact congrArg (vs.any ·) (funext fun v => isOdd_moves h hF hR v)

theorem together_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : together τ (F.val v) = F.val (together σ v) := by
  cases v with
  | sym r => rw [F.val_sym (hF.unknown r)]; exact (F.val_sym (hF.unknown r)).symm
  | real x => rw [F.val_real (pure_behind hF x)]; exact (F.val_real (pure_behind hF x)).symm
  | list r => simp only [Filling.val, together, h.elems r hR, F.vals_eq]
  | _ => rfl

theorem result_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : result τ (F.val v) = (result σ v).map (End.map F.val) := by
  have value (v : Value M) : (if isOdd τ (F.val v) || (match F.val v with | .rest vs => vs.any (isOdd τ) | _ => false) then none else some (.value (F.val v)) : Option (End (Value M))) =
      (if isOdd σ v || (match v with | .rest vs => vs.any (isOdd σ) | _ => false) then none else some (.value v) : Option (End (Value M))).map (End.map F.val) := by
    rw [isOdd_moves h hF hR]
    have : (match F.val v with | .rest vs => vs.any (isOdd τ) | _ => false) = (match v with | .rest vs => vs.any (isOdd σ) | _ => false) := by
      cases v with
      | sym r => rw [F.val_sym (hF.unknown r)]
      | real x => rw [F.val_real (pure_behind hF x)]
      | rest vs => simp only [Filling.val, F.vals_eq]; exact anyOdd_moves h hF hR vs
      | _ => rfl
    rw [this]
    generalize (isOdd σ v || _) = b
    cases b <;> rfl
  have other {v w : Value M} (hv : ∀ t a b, v ≠ .completion t a b) (hw : ∀ t a b, w ≠ .completion t a b) (e : w = F.val v) : result τ w = (result σ v).map (End.map F.val) := by
    have l : result τ w = (let v := together τ w; if isOdd τ v || (match v with | .rest vs => vs.any (isOdd τ) | _ => false) then none else some (.value v)) := by
      cases w <;> first | rfl | exact absurd rfl (hw _ _ _)
    have r : result σ v = (let v := together σ v; if isOdd σ v || (match v with | .rest vs => vs.any (isOdd σ) | _ => false) then none else some (.value v)) := by
      cases v <;> first | rfl | exact absurd rfl (hv _ _ _)
    rw [l, r, e, together_moves h hF hR]
    exact value _
  cases v with
  | completion t v w =>
    simp only [Filling.val, result]
    split
    · rw [isOdd_moves h hF hR]; cases isOdd σ v <;> rfl
    · rw [together_moves h hF hR]; exact value _
  | sym r => rw [F.val_sym (hF.unknown r)]; exact other (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (F.val_sym (hF.unknown r)).symm
  | real x => rw [F.val_real (pure_behind hF x)]; exact other (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (F.val_real (pure_behind hF x)).symm
  | _ => exact other (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl

end

/-! ## Two that come to the same -/

/-- What two instructions come to goes together. Neither of them stops. -/
inductive Together {C W V X : Type} (RV : V → V → Prop) (RL : List V → List V → Prop) (RC : C → C → Prop) (RW : W → W → Prop) : Progress C V W X Fn → Progress C V W X Fn → Prop where
  | next {c d} (h : RC c d) : Together RV RL RC RW (.next c) (.next d)
  | needs {k l} (h : ∀ x, (k x = none ∧ l x = none) ∨ ∃ c d, k x = some c ∧ l x = some d ∧ RC c d) : Together RV RL RC RW (.needs k) (.needs l)
  | calls {f vs ws u w} (ha : RL vs ws) (h : RW u w) : Together RV RL RC RW (.calls f vs u) (.calls f ws w)
  | ends {d e u w} (he : End.Alike RV d e) (h : RW u w) : Together RV RL RC RW (.ends d u) (.ends e w)

section
variable {C W V X : Type} {RV SV : V → V → Prop} {RL SL : List V → List V → Prop} {RC SC : C → C → Prop} {RW SW : W → W → Prop}

theorem Together.self {x : Progress C V W X Fn} (hx : x ≠ .stops) : Together Eq Eq Eq Eq x x := by
  cases x with
  | next c => exact .next rfl
  | needs k => exact .needs fun x => by cases k x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some c => exact .inr ⟨c, c, rfl, rfl, rfl⟩
  | calls f vs c => exact .calls rfl rfl
  | ends e c => exact .ends (End.Alike.refl (fun _ => rfl) e) rfl
  | stops => exact absurd rfl hx

theorem Together.turned {x y : Progress C V W X Fn} (h : Together RV RL RC RW x y) : Together (fun v w => RV w v) (fun v w => RL w v) (fun c d => RC d c) (fun u w => RW w u) y x := by
  cases h with
  | next h => exact .next h
  | needs h =>
    refine .needs fun x => ?_
    rcases h x with ⟨h, h'⟩ | ⟨c, d, h, h', hc⟩
    · exact .inl ⟨h', h⟩
    · exact .inr ⟨d, c, h', h, hc⟩
  | calls ha h => exact .calls ha h
  | ends he h => cases he with
    | value he => exact .ends (.value he) h
    | thrown he => exact .ends (.thrown he) h

theorem Together.comp {x y z : Progress C V W X Fn} (h : Together RV RL RC RW x y) (h' : Together SV SL SC SW y z) :
    Together (fun v w => ∃ u, RV v u ∧ SV u w) (fun v w => ∃ u, RL v u ∧ SL u w) (fun c d => ∃ b, RC c b ∧ SC b d) (fun u w => ∃ v, RW u v ∧ SW v w) x z := by
  cases h with
  | next h => cases h' with | next h' => exact .next ⟨_, h, h'⟩
  | needs h => cases h' with
    | needs h' =>
      refine .needs fun x => ?_
      rcases h x with ⟨h₁, h₂⟩ | ⟨c, d, h₁, h₂, hc⟩
      · rcases h' x with ⟨_, h₃⟩ | ⟨_, _, h₃, _⟩
        · exact .inl ⟨h₁, h₃⟩
        · rw [h₂] at h₃; cases h₃
      · rcases h' x with ⟨h₃, _⟩ | ⟨_, e, h₃, h₄, hd⟩
        · rw [h₂] at h₃; cases h₃
        · rw [h₂] at h₃; cases h₃; exact .inr ⟨c, e, h₁, h₄, _, hc, hd⟩
  | calls ha h => cases h' with
    | calls ha' h' => exact .calls ⟨_, ha, ha'⟩ ⟨_, h, h'⟩
  | ends he h => cases h' with
    | ends he' h' =>
      refine .ends ?_ ⟨_, h, h'⟩
      cases he with
      | value he => cases he' with | value he' => exact .value ⟨_, he, he'⟩
      | thrown he => cases he' with | thrown he' => exact .thrown ⟨_, he, he'⟩

end

/-! ## Each part keeps worlds alike -/

namespace Setting

variable {S : Setting} {F : Filling S.M.toSorts}

theorem Shifted.running {u w : World S.M S.H} (h : S.Shifted F u w) (hF : F.Pure) {fs gs : List (Frame S.M.toSorts)} (hg : Moves F fs gs) : S.Moved F (u.running fs) (w.running gs) :=
  ⟨Eq.trans hg (List.map_congr_left fun f _ => onFrame_eq hF f), h.context, h.agent, h.store, h.host⟩

theorem Moved.world {c d : Config S.M S.H} (h : S.Moved F c d) : S.Shifted F (world c) (world d) := ⟨h.context, h.agent, h.store, h.host⟩

theorem Moved.activations {c d : Config S.M S.H} (h : S.Moved F c d) (hF : F.Pure) : Moves F c.frames d.frames :=
  Eq.trans h.frames (List.map_congr_left fun f _ => (onFrame_eq hF f).symm)

/-- The activations settle the same questions wherever the objects are. -/
theorem isSettled_moves {c d : Config S.M S.H} (h : d.frames = c.frames.map F.frame) : isSettled S.P d = isSettled S.P c := by
  have sort : ∀ fs : List (Frame S.M.toSorts), hasSort (fs.map F.frame) = hasSort fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f with
      | resumed => exact ih
      | alg a pc L d => cases fs with
        | nil => rfl
        | cons g fs => cases g with
          | resumed => exact ih
          | alg b pc' L' d' => exact congrArg (Nat.beq a n%"SortIndexedProperties" || ·) ih
  have all (fs : List (Frame S.M.toSorts)) (q : Asked) : settles (fs.map F.frame) q = settles fs q := by
    cases q with
    | operator | strictEval => cases fs <;> rfl
    | directEval => unfold settles; rw [List.length_map]
    | sorted | copied => exact sort fs
    | _ => rfl
  unfold isSettled
  congr 1
  funext q
  rw [Exact.nextAsks_under h q, h, ← List.map_drop, all]

theorem goOn_moves (hF : F.Pure) {c d : Config S.M S.H} (h : S.Moved F c d) (hc : goOn .nothing S.P c ≠ .stops) (hd : goOn .nothing S.P d ≠ .stops) :
    Together (Moves F) (Moves F) (S.Moved F) (S.Shifted F) (goOn .nothing S.P c) (goOn .nothing S.P d) := by
  have full : isFull d = isFull c := by
    unfold isFull; rw [h.context, contextDepth_eq (S.fills F) hF.knows h.store (by cases c.context with | nil => rfl | cons r cx => exact clear_none _)]
  unfold goOn at hc hd ⊢
  rw [full, isSettled_moves h.frames] at hd ⊢
  cases hf : isFull c || !isSettled S.P c with
  | true => rw [hf] at hc; exact absurd rfl hc
  | false =>
    rw [hf] at hc hd
    have hg := step_goes (K := Knowledge.nothing) S.P (S.fills F) hF.knows (S.blind F hF) (fun h => h) h fun _ => S.plain
    rw [← step_nothing S.plain d] at hg
    simp only
    cases hx : Knowledge.nothing.step S.P S.H c with
    | next x => obtain ⟨y, hy, hu⟩ := hg.next x hx; rw [hy]; exact .next hu
    | needs x k =>
      obtain ⟨y, l, hy, hu⟩ := hg.needs x k hx
      rw [hy]
      exact .needs fun ch => hu.2 ch ch rfl
    | done v x => obtain ⟨y, hy, hu⟩ := hg.done v x hx; rw [hy]; exact .ends (.value (onVal_eq hF v).symm) (Moved.world hu)
    | stop why x => rw [hx] at hc; exact absurd rfl hc

theorem go_moves (hF : F.Pure) {c d : Config S.M S.H} (h : S.Moved F c d) (hc : go S.P c ≠ .stops) (hd : go S.P d ≠ .stops) :
    Together (Moves F) (Moves F) (S.Moved F) (S.Shifted F) (go S.P c) (go S.P d) := by
  have machine (ec : go S.P c = goOn .nothing S.P c) (ed : go S.P d = goOn .nothing S.P d) : Together (Moves F) (Moves F) (S.Moved F) (S.Shifted F) (go S.P c) (go S.P d) := by
    rw [ec] at hc ⊢; rw [ed] at hd ⊢; exact goOn_moves hF h hc hd
  have other (ec : go S.P c = goOn (keeping c.store) S.P c) (ed : go S.P d = goOn (keeping d.store) S.P d) :
      Together (Moves F) (Moves F) (S.Moved F) (S.Shifted F) (go S.P c) (go S.P d) :=
    machine (ec.trans (goOn_keeping S.plain (ec ▸ hc))) (ed.trans (goOn_keeping S.plain (ed ▸ hd)))
  have hk := S.fills F
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  obtain ⟨fs', cx', ag', τ, s', k'⟩ := d
  obtain ⟨hf, hx, ha, hs, hh⟩ := id h
  change fs' = fs.map F.frame at hf
  subst hf
  change S.moved F σ τ at hs
  rcases fs with _ | ⟨f, fs⟩
  · exact other rfl rfl
  · cases f with
    | resumed => exact other rfl rfl
    | alg a pc L n =>
      have called := functionOf_moves hk hF hs (local? L 0)
      cases hp : spot a pc with
      | prepares => exact machine (by simp only [go, hp]) (by simp only [go, List.map_cons, Filling.frame, hp])
      | other => exact other (by simp only [go, hp]) (by simp only [go, List.map_cons, Filling.frame, hp])
      | begins =>
        have hm := made_moves hk hF L.toList hs
        simp only [go, List.map_cons, Filling.frame, hp, Filling.locals, hm.1, activation_moves] at hc ⊢
        cases ha' : activation S.P pc (made L.toList σ).1 n with
        | none => rw [ha'] at hc; exact absurd rfl hc
        | some f => exact .next ⟨rfl, hx, ha, hm.2, hh⟩
      | ended =>
        simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, result_moves hk hF hs] at hc ⊢
        cases hr : result σ (local? L 0) with
        | none => rw [hr] at hc; exact absurd rfl hc
        | some e => exact .ends (by cases e <;> first | exact .value (onVal_eq hF _).symm | exact .thrown (onVal_eq hF _).symm) ⟨hx, ha, hs, hh⟩
      | entering =>
        cases hq : functionOf σ (local? L 0) with
        | none =>
          rw [hq] at called
          exact other (by simp only [go, hp, hq]) (by simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, called]; rfl)
        | some q =>
          rw [hq] at called
          simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, called, hq, Option.map_some, Called.on] at hc ⊢
          have hm := activation_moves (F := F) S.P n%"React.EvaluateBody" [local? L 0, local? L 1, .math (.int (.ofNat q.count)), .bool q.rest] n
          simp only [List.map_cons, List.map_nil, Filling.val] at hm
          rw [hm]
          cases hq' : activation S.P n%"React.EvaluateBody" [local? L 0, local? L 1, .math (.int (.ofNat q.count)), .bool q.rest] n with
          | none => rw [hq'] at hc; exact absurd rfl hc
          | some f => exact .next ⟨rfl, hx, ha, hs, hh⟩
      | body =>
        simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, called] at hc ⊢
        cases hq : functionOf σ (local? L 0) with
        | none => rw [hq] at hc; exact absurd rfl hc
        | some q =>
          rw [hq] at hc
          cases hl : local? L 1 with
          | list l =>
            rw [hl] at hc
            have running : isRunning n%"ParseJSON" (.alg a pc (F.locals L) n :: fs.map F.frame) = isRunning n%"ParseJSON" (.alg a pc L n :: fs) := isRunning_eq (F := F) _ (.alg a pc L n :: fs)
            simp only [Option.map_some, Filling.val, Called.on, hk.elems l hs, ← List.map_append, anyOdd_moves hk hF hs, running] at hc ⊢
            cases hb : (q.captured ++ S.M.elems σ l).any (isOdd σ) || isRunning n%"ParseJSON" (.alg a pc L n :: fs) with
            | true => rw [hb] at hc; exact absurd rfl hc
            | false => exact .calls (List.map_congr_left fun v _ => (onVal_eq hF v).symm) h.world
          | _ => rw [hl] at hc; exact absurd rfl hc
      | text =>
        cases hq : functionOf σ (local? L 0) with
        | none =>
          rw [hq] at called
          exact other (by simp only [go, hp, hq]) (by simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, called]; rfl)
        | some q => simp only [go, hp, hq] at hc; exact absurd rfl hc

/-! ## All together -/

theorem chain_moves : ∀ {m : List (Link S.M)} {c d : Config S.M S.H}, Chain S.Moved m c d → S.GoesOn c →
    Together (Chain Moves m) (Chain Moves m) (Chain S.Moved m) (Chain S.Shifted m) (go S.P c) (go S.P d)
  | [], c, _, h, hc => by cases h; exact Together.self (hc [] c rfl).1
  | l :: m, c, e, ⟨d, hl, hs⟩, hc => by
    have hc₀ := (hc [] c rfl).1
    have hd : S.GoesOn d := fun n x hx => hc (l :: n) x ⟨d, hl, hx⟩
    have hd₀ := (hd [] d rfl).1
    have ih := chain_moves hs hd
    obtain ⟨F, hF, b⟩ := l
    cases b with
    | true => exact (go_moves hF hl hc₀ hd₀).comp ih
    | false => exact (go_moves hF hl hd₀ hc₀).turned.comp ih

variable (S) in
/-- spec 001 FR2: nobody can tell two worlds of JavaScript apart that differ only in where the objects are, and in what nobody can get to. -/
def likeness : Likeness S.meaning where
  Match := Match
  later := Match.Less
  value m (v : Value S.M) (w : Value S.M) := Alike m v w
  world m u w := ∃ c, Chain S.Shifted c u w ∧ m.Keeps c ∧ ∀ r, m.has r → Has u.store r
  going m g h := ∃ c, Chain S.Moved c g h ∧ m.Keeps c ∧ ∀ r, m.has r → Has g.store r
  waiting m (g : Config S.M S.H) (h : Config S.M S.H) := Alike m g.frames h.frames
  asks m g h := ∃ c, Chain S.Moved c g h ∧ m.Keeps c
  leaves m u w := ∃ c, Chain S.Shifted c u w ∧ m.Keeps c

/-- The values of an instruction one by one, and all together. -/
theorem pairs_alike {m : Match} {vs ws : List (Value S.M)} : Pairs (S.likeness.value m) vs ws ↔ Alike m vs ws := (alike_list (X := Value S.M)).symm

theorem frames_alike {m : Match} {vs ws : List (Value S.M)} (op : Op) (h : Alike m vs ws) : Alike m (op.plan vs).frames (op.plan ws).frames :=
  ⟨fun r hr => h.1 r (plan_refs op vs r hr), by rw [h.2, ← frames_on, ← plan_on]; rfl⟩

theorem step_eq {c : Config S.M S.H} (h : S.GoesOn c) : S.meaning.step c = go S.P c := ite_eq_left h

theorem step_stops {c : Config S.M S.H} (h : ¬S.GoesOn c) : S.meaning.step c = .stops := ite_eq_right h

theorem going_steps {m : Match} {g h : Config S.M S.H} (hg : S.likeness.going m g h) : S.likeness.Steps m g h (S.meaning.step g) (S.meaning.step h) := by
  obtain ⟨c, hc, hm, hh⟩ := hg
  by_cases hg : S.GoesOn g
  · have hh' : S.GoesOn h := fun n x hx => hg (c ++ n) x (hc.append hx)
    rw [step_eq hg, step_eq hh']
    have there := (hg [] g rfl).2
    have has := go_has S.plain S.cells S.answers S.keeps g
    have frames : Chain Moves c g.frames h.frames := Chain.map (f := Config.frames) (fun F hF _ _ h => Moved.activations h hF) hc
    have := chain_moves hc hg
    revert this there has
    generalize go S.P g = x, go S.P h = y
    intro there has ht
    cases ht with
    | next h => exact .next (L := S.likeness) (n := m) (.refl m) ⟨c, h, hm, fun r hr => has r (hh r hr)⟩
    | needs h =>
      refine .needs (L := S.likeness) fun x => ?_
      rcases h x with h | ⟨g', h', e, e', hx⟩
      · exact .inl h
      · exact .inr ⟨m, g', h', e, e', .refl m, c, hx, hm, fun r hr => has x g' e r (hh r hr)⟩
    | @calls f vs ws u w ha hw =>
      have hn : m.Less (.of c (Has u.store)) := Match.less_of hm fun r hr => has r (hh r hr)
      exact .calls (L := S.likeness) (n := .of c (Has u.store)) hn (pairs_alike.2 (alike_of_chain ha there.1)) ⟨c, hw, Match.of_keeps, fun r hr => hr.1⟩
        (alike_of_chain frames there.2)
    | @ends d e u w he hw =>
      have hn : m.Less (.of c (Has u.store)) := Match.less_of hm fun r hr => has r (hh r hr)
      refine .ends (L := S.likeness) (n := .of c (Has u.store)) hn ?_ ⟨c, hw, Match.of_keeps, fun r hr => hr.1⟩
      cases he with
      | value he => exact .value (alike_of_chain he there)
      | thrown he => exact .thrown (alike_of_chain he there)
  · rw [step_stops hg]; exact .stops

/-- How something goes on with a value that came back. -/
theorem alike_end {m : Match} {d e : End (Value S.M)} (h : End.Alike (Alike m) d e) : Alike m d e := by
  cases h with
  | value h => exact ⟨h.1, congrArg End.value h.2⟩
  | thrown h => exact ⟨h.1, congrArg End.thrown h.2⟩

/-- The instructions can't tell either. -/
theorem likeness_lawful : S.likeness.Lawful where
  refl := Match.Less.refl
  trans := Match.Less.trans
  value_later h hv := Alike.later hv h
  waiting_later h hw := Alike.later hw h
  self g := ⟨.nothing, [], rfl, fun _ h => h.elim, fun _ h => h.elim⟩
  going_asks := fun ⟨c, hc, hm, _⟩ => ⟨c, hc, hm⟩
  asks_same {m g h k l} ha hk hl x := by
    obtain ⟨c, hc, _⟩ := ha
    have := going_steps (S := S) (m := .nothing) ⟨c, hc, fun _ h => h.elim, fun _ h => h.elim⟩
    rw [hk, hl] at this
    cases this with
    | needs h => rcases h x with ⟨h, h'⟩ | ⟨_, _, _, h, h', _⟩ <;> simp only [h, h', reduceCtorEq]
  world_leaves := fun ⟨c, hc, hm, _⟩ => ⟨c, hc, hm⟩
  comp {m n s t u} h h' := by
    refine ⟨Match.comp m n, ?_⟩
    cases h with
    | waits h => cases h' with
      | waits h' =>
        obtain ⟨c, hc, hm⟩ := h
        obtain ⟨c', hc', hm'⟩ := h'
        exact .waits (L := S.likeness) ⟨c ++ c', hc.append hc', hm.comp hm'⟩
    | ended he hw => cases h' with
      | ended he' hw' =>
        obtain ⟨c, hc, hm⟩ := hw
        obtain ⟨c', hc', hm'⟩ := hw'
        refine .ended (L := S.likeness) ?_ ⟨c ++ c', hc.append hc', hm.comp hm'⟩
        cases he with
        | value he => cases he' with | value he' => exact .value (Alike.comp he he')
        | thrown he => cases he' with | thrown he' => exact .thrown (Alike.comp he he')
  answer {m vs ws} a h := by
    obtain ⟨hm, e⟩ := pairs_alike.1 h
    rw [e]
    exact (answer_on a vs fun r hr t ht => m.apart (hm r hr) (hm t ht)).symm
  undefined m := ⟨fun _ h => (List.not_mem_nil h).elim, rfl⟩
  parts {m v w} h := by
    obtain ⟨hm, e⟩ := h
    exact pairs_alike.2 ⟨fun r hr => hm r (parts_refs v r hr), by rw [e]; exact parts_on v⟩
  start {m vs ws u w} op ha hw := by
    obtain ⟨c, hc, hm, hh⟩ := hw
    have hf := frames_alike op (pairs_alike.1 ha)
    exact ⟨c, Chain.map (f := fun p : World S.M S.H × List (Frame S.M.toSorts) => p.1.running p.2) (fun F hF _ _ h => h.1.running hF h.2) (hc.and (chain_of_alike hf hm)), hm, hh⟩
  step := going_steps
  back {m g h d e u w} hg he hw := by
    obtain ⟨c, hc, hm, hh⟩ := hw
    have he := alike_end he
    have hf : Alike m (comeBack d g.frames) (comeBack e h.frames) :=
      ⟨fun r hr => (comeBack_refs d g.frames r hr).elim (he.1 r) (hg.1 r), by rw [he.2, hg.2]; exact comeBack_on d g.frames⟩
    exact ⟨c, Chain.map (f := fun p : World S.M S.H × List (Frame S.M.toSorts) => p.1.running p.2) (fun F hF _ _ h => h.1.running hF h.2) (hc.and (chain_of_alike hf hm)), hm, hh⟩

/-- What ended is like itself. -/
theorem ended_self (e : End (Value S.M)) (w : World S.M S.H) : ∃ m, S.likeness.Sees m (.ended e w) (.ended e w) :=
  ⟨.all, .ended (L := S.likeness) (End.Alike.refl (fun v => Alike.all v) e) ⟨[], rfl, .all⟩⟩

end Setting

end ReactCompiler.Code
