import Facts.Step

/-!
# Where nothing is unknown

The step of `Facts.Knowledge` is lean-web's own when nothing is unknown, but that it stops where the facts have no proof (`step_own`).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Ecma.Notation Facts

/-! ## The filling that changes nothing -/

section
variable {S : Sorts}

/-- Every cell is where it was, and nothing is unknown. -/
def same : Filling S where
  addr r := r
  addr_inj h := h
  unknown _ := none

theorem same_pure : (same : Filling S).Pure := ⟨fun _ => rfl, fun _ => rfl⟩

mutual
theorem same_val : ∀ v : Val S, same.val v = v
  | .completion t v w => by rw [Filling.val, same_val v, same_val w]
  | .closure a vs => by rw [Filling.val, same_vals vs]
  | .prop o k => by rw [Filling.val, same_val k]; rfl
  | .rest vs => by rw [Filling.val, same_vals vs]
  | .real x => same.val_real (by unfold Filling.behind; cases marked x <;> rfl)
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem same_vals : ∀ vs : List (Val S), same.vals vs = vs
  | [] => rfl
  | v :: vs => by rw [Filling.vals, same_val v, same_vals vs]
end

theorem map_same {α : Type} {f : α → α} (h : ∀ a, f a = a) (as : List α) : as.map f = as := (List.map_congr_left fun a _ => h a).trans (List.map_id' as)

theorem map_val (vs : List (Val S)) : vs.map same.val = vs := map_same same_val vs

theorem same_lang (v : LanguageValue S) : same.lang v = v := by
  obtain ⟨v, h⟩ := v
  exact (LanguageValue.mk.injEq _ _ _ _).mpr (same_val v)

theorem same_key (k : Key S) : same.key k = k := by cases k <;> rfl

theorem same_property (p : Property S) : same.property p = p := by cases p <;> simp only [Filling.property, same_lang]

theorem same_binding (b : Binding S) : same.binding b = b := by cases b <;> simp only [Filling.binding, same_lang, same_val]

theorem same_locals (L : Array (Val S)) : same.locals L = L := by unfold Filling.locals; rw [map_val]

theorem same_frame (f : Frame S) : same.frame f = f := by
  cases f with
  | alg id pc L d => rw [Filling.frame, same_locals]
  | resumed c d => rfl

theorem same_fields (fs : List (Name × Val S)) : same.fields fs = fs := map_same (fun p => by rw [same_val]) fs

theorem same_addrs (rs : List Ref) : rs.map (same : Filling S).addr = rs := map_same (fun _ => rfl) rs

end

section
variable {M : Model} {H : HostOps M} {P : Machine.Program}

theorem same_env (E : Env M) : same.env E = E := by
  unfold Filling.env
  rw [map_same same_frame, same_addrs]; rfl

theorem same_fills (M : Model) : Fills M same Eq where
  kind _ h := by rw [h]; rfl
  field _ _ h := by rw [h, same_val]; rfl
  fields _ h := by rw [h, same_fields]; rfl
  elems _ h := by rw [h, map_val]; rfl
  prop _ _ h := by rw [h, same_key, show same.property = id from funext same_property, Option.map_id]; rfl
  propKeys _ h := by rw [h, map_same same_key]; rfl
  props _ h := by rw [h, map_same fun p => by rw [same_key, same_property]]; rfl
  binding _ _ h := by rw [h, show same.binding = id from funext same_binding, Option.map_id]; rfl
  bindings _ h := by rw [h, map_same fun p => by rw [same_binding]]; rfl
  suspended _ h := by rw [h, map_same same_frame]; rfl
  alloc_ref _ _ h := by rw [h, same_fields]; rfl
  alloc _ _ h := by rw [h, same_fields]
  setField _ _ _ h := by rw [h, same_val]; rfl
  setElems _ _ h := by rw [h, map_val]; rfl
  extend _ _ _ h := by rw [h, map_val]; rfl
  setElem _ _ _ h := by rw [h, same_val]; rfl
  push _ _ h := by rw [h, same_val]; rfl
  removeFirst _ h := by rw [h]; rfl
  setProp _ _ _ h := by rw [h, same_key, same_property]; rfl
  removeProp _ _ h := by rw [h, same_key]; rfl
  setBinding _ _ _ h := by rw [h, same_binding]; rfl
  removeBinding _ _ h := by rw [h]; rfl
  setSuspended _ _ h := by rw [h, map_same same_frame]; rfl
  implementation {σ τ} what args h _ _ := by
    rw [h, map_val]
    cases M.implementation what args τ with
    | none => exact .none
    | some r => cases r with
      | error what => exact .error
      | ok q =>
        obtain ⟨v, υ⟩ := q
        have := AnswerFilled.ok (F := (same : Filling M.toSorts)) (v := v) (σ := υ) rfl
        rwa [same_val] at this

/-- It failed, or it is the same. -/
def OrFails {α : Type} (x y : Res M α) : Prop := (∃ why σ, x = .fail why σ) ∨ x = y

theorem OrFails.of {α : Type} {to : α → α} (ht : ∀ a, to a = a) {x y : Res M α} (h : Alike same Eq to x y) : OrFails x y := by
  cases h with
  | fail => exact .inl ⟨_, _, rfl⟩
  | ok h => exact .inr (by rw [ht, h])

variable {E : Env M} {L : Locals M} {σ : M.Store}

theorem eval_own (e : Exp) : OrFails (Knowledge.nothing.eval E L e σ) (Machine.eval E L e σ) := by
  have := eval_alike (E := E) (L := L) (same_fills M) same_pure.knows e (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of same_val this

theorem evalAll_own (es : List Exp) : OrFails (Knowledge.nothing.evalAll E L es σ) (Machine.evalAll E L es σ) := by
  have := evalAll_alike (E := E) (L := L) (same_fills M) same_pure.knows es (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of map_val this

theorem evalArgs_own (es : List Exp) : OrFails (Knowledge.nothing.evalArgs E L es σ) (Machine.evalArgs E L es σ) := by
  have := evalArgs_alike (E := E) (L := L) (same_fills M) same_pure.knows es (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of map_val this

theorem test_own (t : Test) : OrFails (Knowledge.nothing.test E L t σ) (Machine.test E L t σ) := by
  have := test_alike (E := E) (L := L) (same_fills M) same_pure.knows t (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of (fun _ => rfl) this

theorem seekNext_own (c : Test) (x r most : Nat) : OrFails (Knowledge.nothing.seekNext E c x r most L σ) (Machine.seekNext E c x r most L σ) := by
  have := seekNext_alike (E := E) (same_fills M) same_pure.knows c x r most L (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of (fun q => by rw [same_locals]) this

theorem lookFor_own (what : Search) (x : Nat) (xs : Exp) (c : Test) : OrFails (Knowledge.nothing.lookFor E L what x xs c σ) (Machine.lookFor E L what x xs c σ) := by
  have := lookFor_alike (E := E) (same_fills M) same_pure.knows what x xs c L (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of (fun q => by rw [show same.val = id from funext same_val, Option.map_id]; rfl) this

theorem lookForFirst_own (x rest : Nat) (xs : Exp) (c : Test) : OrFails (Knowledge.nothing.lookForFirst E L x rest xs c σ) (Machine.lookForFirst E L x rest xs c σ) := by
  have := lookForFirst_alike (E := E) (same_fills M) same_pure.knows x rest xs c L (σ := σ) rfl
  rw [same_env, same_locals] at this
  exact .of (fun q => by rw [same_locals]) this

/-! ## The step -/

/-- It stopped, or it is the same. -/
def OrStops (x y : StepResult M H) : Prop := (∃ why c, x = .stop why c) ∨ x = y

/-- What goes on with a result, and stops when there is none. -/
theorem OrFails.goes {α : Type} {x y : Res M α} (h : OrFails x y) {f : Res M α → StepResult M H} (hf : ∀ why σ, ∃ why' c, f (.fail why σ) = .stop why' c) : OrStops (f x) (f y) := by
  rcases h with ⟨why, σ, rfl⟩ | rfl
  · exact .inl (hf why σ)
  · exact .inr rfl

theorem act_own (a : Action) (vs : List (Value M)) (cx : List Ref) : (∃ why τ, Knowledge.nothing.act a E vs σ cx = .fail why τ) ∨ Knowledge.nothing.act a E vs σ cx = Act.run a E vs σ cx := by
  have h := act_alike (E := E) (same_fills M) same_pure.knows (σ := σ) rfl a vs cx
  rw [same_env, map_val, same_addrs] at h
  revert h
  generalize Knowledge.nothing.act a E vs σ cx = x, Act.run a E vs σ cx = y
  intro h
  cases h with
  | fail => exact .inl ⟨_, _, rfl⟩
  | ok h => exact .inr (by rw [h, same_addrs])

mutual
/-- No unknown is in a value where nothing is unknown. -/
theorem nothing_clear {S : Sorts} : ∀ v : Val S, Knowledge.nothing.clear v = true
  | .real x => by unfold Knowledge.clear Knowledge.ofReal; cases marked x <;> rfl
  | .completion t v w => by rw [Knowledge.clear, nothing_clear v, nothing_clear w]; rfl
  | .closure a vs => by rw [Knowledge.clear, nothing_clears vs]
  | .rest vs => by rw [Knowledge.clear, nothing_clears vs]
  | .prop o k => by rw [Knowledge.clear, nothing_clear k]
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem nothing_clears {S : Sorts} : ∀ vs : List (Val S), Knowledge.nothing.clears vs = true
  | [] => rfl
  | v :: vs => by rw [Knowledge.clears, nothing_clear v, nothing_clears vs]; rfl
end

theorem nothing_clearDepth : ∀ cx, Knowledge.nothing.clearDepth σ cx = true
  | [] => rfl
  | _ :: _ => nothing_clear _

theorem tooMuch_own {cx : List Ref} {f : Callee} {vs : List (Value M)} {w : Option Name} (h : Knowledge.nothing.tooMuch σ cx f vs = some w) : Machine.tooMuch σ cx f vs = w := by
  cases f <;> try exact Option.some.inj h
  simp only [Knowledge.tooMuch] at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem resolve_own {f : Callee} {vs : List (Value M)} {t : Target M} (h : Knowledge.nothing.resolve E σ f vs = .ok t) : Machine.resolve E σ f vs = .ok t := by
  unfold Knowledge.resolve at h
  split at h
  · next t' e =>
    rw [e]
    split at h
    · split at h
      · cases h
      · exact h
    · exact h
  · cases h

section
variable (alg : AlgId) (pc : Nat) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

theorem exec_own (i : Instr) : OrStops (Knowledge.nothing.exec alg pc L dst fs cx ag k p H h E σ i) (Machine.exec alg pc L dst fs cx ag k p H h E σ i) := by
  cases i with
  | eval d e => exact (eval_own e).goes (f := putIn alg pc L dst fs cx ag h k p d) fun _ _ => ⟨_, _, rfl⟩
  | setField r f e => exact (evalAll_own _).goes (f := putInField alg pc L dst fs cx ag h k p f) fun _ _ => ⟨_, _, rfl⟩
  | setElem l i e => exact (evalAll_own _).goes (f := putInList alg pc L dst fs cx ag h k p) fun _ _ => ⟨_, _, rfl⟩
  | act a args =>
    rcases evalArgs_own (E := E) (L := L) (σ := σ) args with ⟨why, τ, e⟩ | e
    · exact .inl ⟨_, _, by simp only [Knowledge.exec, e]; rfl⟩
    · simp only [Knowledge.exec, Machine.exec, ← e]
      cases Knowledge.nothing.evalArgs E L args σ with
      | fail why τ => exact .inl ⟨_, _, rfl⟩
      | ok vs τ =>
        rcases act_own (E := E) (σ := τ) a vs cx with ⟨why, υ, e⟩ | e
        · exact .inl ⟨_, _, by simp only [Knowledge.actOn, e]; rfl⟩
        · exact .inr (by simp only [Knowledge.actOn, Machine.actOn, e])
  | call d f args =>
    rcases evalArgs_own (E := E) (L := L) (σ := σ) args with ⟨why, τ, e⟩ | e
    · exact .inl ⟨_, _, by simp only [Knowledge.exec, e]; rfl⟩
    · simp only [Knowledge.exec, Machine.exec, ← e]
      cases Knowledge.nothing.evalArgs E L args σ with
      | fail why τ => exact .inl ⟨_, _, rfl⟩
      | ok vs τ =>
        unfold Knowledge.callWith Machine.callWith
        simp only
        cases ht : Knowledge.nothing.tooMuch τ cx f vs with
        | none => exact .inl ⟨_, _, rfl⟩
        | some w =>
        rw [tooMuch_own ht]
        cases w with
        | some which => exact .inr rfl
        | none =>
          cases hr : Knowledge.nothing.resolve E τ f vs with
          | error why => exact .inl ⟨_, _, rfl⟩
          | ok t =>
            simp only [resolve_own hr]
            unfold Knowledge.enter Machine.enter
            simp only
            cases E.prog.def? t.alg with
            | none => exact .inl ⟨_, _, rfl⟩
            | some df => cases df with
              | host => exact .inr rfl
              | proc q =>
                simp only
                split
                · next hn =>
                  refine .inr ?_
                  cases bindArgs t.lenient q.params t.args τ with
                  | ok vs σ => simp only [Machine.asked, Proc.known, hn]
                  | fail => rfl
                · exact .inl ⟨_, _, rfl⟩
  | ret e => exact (eval_own e).goes (f := returned alg pc L dst fs cx ag h k p) fun _ _ => ⟨_, _, rfl⟩
  | returnIfAbrupt d e => exact (eval_own e).goes (f := unwrapped alg pc L dst fs cx ag h k p d) fun _ _ => ⟨_, _, rfl⟩
  | mustBeNormal d e => exact (eval_own e).goes (f := normalOnly alg pc L dst fs cx ag h k p d) fun _ _ => ⟨_, _, rfl⟩
  | jump skip => exact .inr rfl
  | loop back => exact .inr rfl
  | next x r skip => exact .inr rfl
  | branch t skip => exact (test_own t).goes (f := branchOn alg pc L dst fs cx ag h k p skip) fun _ _ => ⟨_, _, rfl⟩
  | assert t => exact (test_own t).goes (f := assertThat alg pc L dst fs cx ag h k p) fun _ _ => ⟨_, _, rfl⟩
  | nextSuch x r c skip => exact (seekNext_own c x r _).goes (f := nextFound alg pc L dst fs cx ag h k p skip) fun _ _ => ⟨_, _, rfl⟩
  | first x r xs c skip => exact (lookForFirst_own x r xs c).goes (f := firstFound alg pc L dst fs cx ag h k p skip) fun _ _ => ⟨_, _, rfl⟩
  | search what d x xs c => exact (lookFor_own what x xs c).goes (f := searched alg pc L dst fs cx ag h k p what d x) fun _ _ => ⟨_, _, rfl⟩
  | resume d c v => exact (evalAll_own _).goes (f := resumeWith alg pc L dst fs cx ag h k p d) fun _ _ => ⟨_, _, rfl⟩
  | suspend d r v c => exact (evalAll_own _).goes (f := suspendWith alg pc L dst fs cx ag h k p d) fun _ _ => ⟨_, _, rfl⟩
  | unsupported => exact .inl ⟨_, _, rfl⟩

end

/-- Where the step with facts goes on, ends or asks, it is the machine's own. -/
theorem step_own (c : Config M H) : OrStops (Knowledge.nothing.step P H c) (Machine.step P H c) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact .inl ⟨_, _, rfl⟩
  · cases f with
    | resumed => exact .inl ⟨_, _, rfl⟩
    | alg alg pc L dst =>
      simp only [Knowledge.step]
      show OrStops _ (runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc))
      split
      · next p i hl =>
        rw [hl]
        rcases exec_own (L := L) (E := ⟨P, fs, cx, ag⟩) (σ := σ) alg pc dst fs cx ag h (k + 1) p i with ⟨why, c, e⟩ | e
        · exact .inl ⟨_, _, e⟩
        · show OrStops _ (seenByProgram P (k + 1) _)
          rw [← e]
          cases Knowledge.nothing.exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i <;> first
            | exact .inr rfl
            | exact .inl ⟨_, _, rfl⟩
      · exact .inl ⟨_, _, rfl⟩

end

end ReactCompiler.Code
