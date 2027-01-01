import Facts.Source
import ReactCompiler.Code.Memory
import ReactCompiler.Flow.Kept

/-!
# What the passes know of single instructions

Constant propagation and the removal of dead code ask what an instruction gives for constants, whether it can go, and what a question answers. Here are the answers for JavaScript, each with its
proof from what the machine does (`known_lawful`), so that the check of a pass may use them (spec 002 FR1).

What isn't here yet: arithmetic with constants, and instructions that only make an object that nobody looks at.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts.Memory
open Ecma.Notation (NumberLit)

/-! ## What is known -/

/-- What an instruction gives when it has its value at once. -/
def Op.gives? : Op → List (Option Primitive) → Option Primitive
  | .primitive p, [] => some p
  | .jsxText t, [] => some (.string t)
  | .typeCast, [p] => p
  | .unary .void, [_] | .startMemoize _, _ | .finishMemoize _, [] => some .undefined
  | _, _ => none

/-- Whether it does nothing but give a constant, whatever its operands are. -/
def Op.isIdle : Op → Bool
  | .primitive _ | .jsxText _ | .unary .void | .startMemoize _ | .finishMemoize _ => true
  | _ => false

/-- Whether a constant counts as true. What a fraction is rounded to isn't known here. -/
def Primitive.isTrue? : Primitive → Option Bool
  | .undefined | .null => some false
  | .boolean b => some b
  | .string s => some !s.units.isEmpty
  | .number .nan | .number .negativeZero => some false
  | .number _ => none

def Ask.known : Ask → Primitive → Option Bool
  | .always, _ => some true
  | .truth, p => p.isTrue?
  | .falsehood, p => p.isTrue?.map (!·)
  | .present, .undefined | .present, .null => some false
  | .present, _ => some true
  | .same, _ => none

/-- The name of a property that a String is, if no half of a surrogate pair is in it. -/
def nameOf (s : Utf16) : Option String :=
  let x := Facts.Source.toText s.units
  if Utf16.ofString x = s then some x else none

/-- The property that a constant key is. -/
def Primitive.property? : Primitive → Option Property
  | .string s => (nameOf s).map .name
  | .number (.rational (.ofNat i) 1) => some (.index i)
  | _ => none

/-- `o["k"]` is `o.k`, and a key that is an index is part of the instruction, too. -/
def Op.turn : Op → List (Option Primitive) → Option (Op × List Nat)
  | .computedLoad, [_, some k] => k.property?.map fun p => (.propertyLoad p, [0])
  | .computedStore, [_, some k, _] => k.property?.map fun p => (.propertyStore p, [0, 2])
  | .computedDelete, [_, some k] => k.property?.map fun p => (.propertyDelete p, [0])
  | _, _ => none

def knows : Knows Op Ask where
  Const := Primitive
  undefined := .undefined
  gives := Op.gives?
  idle := Op.isIdle
  calm := Op.isIdle
  answer := Ask.known
  turns := Op.turn
  literal p := some (.primitive p)

/-- The same with the value of each constant on the machine. -/
def Setting.known (S : Setting) : Known S.meaning := { knows with value := Primitive.value }

example (S : Setting) : S.known.toKnows = knows := rfl

/-! ## It is so -/

section
variable {M : Model}

theorem primitive_refs (p : Primitive) : (p.value : Value M).refs = [] := by
  cases p with
  | number x => cases x with
    | infinity n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

/-- There are no objects in a constant. -/
theorem primitive_on (p : Primitive) (s : Ref → Ref) : onVal s (p.value : Value M) = p.value := by
  cases p with
  | number x => cases x with
    | infinity n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem result_primitive (σ : M.Store) (p : Primitive) : result σ p.value = some (.value p.value) := by
  cases p with
  | number x => cases x with
    | infinity n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem fits_none {C V : Type} {value : C → V} {cs : List (Option C)} {vs : List V} (h : Fits value cs vs) : cs.length = vs.length := by
  induction h with
  | nil => rfl
  | any _ ih | const _ ih => simp only [List.length_cons, ih]

theorem gives_plan {op : Op} {cs : List (Option Primitive)} {c : Primitive} {vs : List (Value M)} (h : op.gives? cs = some c) (hf : Fits Primitive.value cs vs) : op.plan vs = .gives c.value := by
  unfold Op.gives? at h
  split at h
  · cases hf; cases h; rfl
  · cases hf; cases h; rfl
  · subst h; cases hf with | const hf => cases hf; rfl
  · cases h
    cases hf with | any hf | const hf => cases hf; rfl
  · cases h; cases vs <;> rfl
  · cases hf; cases h; rfl
  · cases h

theorem idle_plan {op : Op} (h : op.isIdle = true) (vs : List (Value M)) : (∃ p : Primitive, op.plan vs = .gives p.value) ∨ op.plan vs = .stops := by
  unfold Op.isIdle at h
  split at h
  · rename_i p; cases vs with
    | nil => exact .inl ⟨p, rfl⟩
    | cons => exact .inr rfl
  · rename_i t; cases vs with
    | nil => exact .inl ⟨.string t, rfl⟩
    | cons => exact .inr rfl
  · rcases vs with _ | ⟨_, _ | _⟩
    · exact .inr rfl
    · exact .inl ⟨.undefined, rfl⟩
    · exact .inr rfl
  · exact .inl ⟨.undefined, by cases vs <;> rfl⟩
  · cases vs with
    | nil => exact .inl ⟨.undefined, rfl⟩
    | cons => exact .inr rfl
  · cases h

theorem isTrue_known {p : Primitive} {b : Bool} (h : p.isTrue? = some b) : isTrue (p.value : Value M) = b := by
  have same (x : M.Number) : M.numIs x x = true := (M.laws.numIs_iff x x).2 rfl
  unfold Primitive.isTrue? at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i s
    cases h
    show (!(M.strLength (M.strLit s) == 0)) = !s.units.isEmpty
    rw [M.laws.strLength_eq, M.laws.strUnits_lit]
    cases s.units <;> rfl
  · cases h
    show (!(isZero M.numNaN || M.numIs M.numNaN M.numNaN)) = false
    rw [same, Bool.or_true]; rfl
  · cases h
    show (!((M.numIs M.numNegZero _ || M.numIs M.numNegZero M.numNegZero) || _)) = false
    rw [same, Bool.or_true, Bool.true_or]; rfl
  · cases h

theorem ask_known {a : Ask} {p : Primitive} {b : Bool} (h : a.known p = some b) : a.answer [(p.value : Value M)] = b := by
  cases a with
  | always => cases p <;> cases h <;> rfl
  | truth => exact isTrue_known (by cases p <;> exact h)
  | falsehood =>
    have h : p.isTrue?.map (!·) = some b := by cases p <;> exact h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg (!·) (isTrue_known hc)
  | present =>
    cases p with
    | number x => cases h; cases x with
      | infinity n => cases n <;> rfl
      | _ => rfl
    | _ => cases h; rfl
  | same => cases p <;> cases h

theorem nameOf_eq {s : Utf16} {x : String} (h : nameOf s = some x) : Utf16.ofString x = s := by
  unfold nameOf at h
  simp only at h
  split at h
  · cases h; assumption
  · cases h

theorem property_value {p : Primitive} {q : Property} (h : p.property? = some q) : (p.value : Value M) = q.value := by
  unfold Primitive.property? at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [← nameOf_eq hx]; rfl
  · cases h; rfl
  · cases h

/-- The new instruction begins as the old one would. -/
theorem turn_plan {op op' : Op} {cs : List (Option Primitive)} {keep : List Nat} {vs : List (Value M)} (h : op.turn cs = some (op', keep)) (hf : Fits Primitive.value cs vs) :
    op.plan vs = op'.plan (picks keep vs) := by
  unfold Op.turn at h
  split at h
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    cases hf with | any hf | const hf => cases hf with | const hf => cases hf; simp only [Op.plan, property_value hp]; rfl
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    cases hf with | any hf | const hf => cases hf with | const hf => cases hf with | any hf | const hf => cases hf; simp only [Op.plan, property_value hp]; rfl
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    cases hf with | any hf | const hf => cases hf with | const hf => cases hf; simp only [Op.plan, property_value hp]; rfl
  · cases h

end

namespace Setting
variable {S : Setting}

/-- An instruction that has its value at once ends with it, and nothing has changed. -/
theorem step_gives (p : Primitive) (w : World S.M S.H) : S.meaning.step (w.running (Plan.gives p.value).frames) = .ends (.value p.value) w := by
  have ends {c : Config S.M S.H} (hf : c.frames = (Plan.gives p.value).frames) : go S.P c = .ends (.value p.value) (world c) := by
    have hs : spot instruction 0 = .ended := by decide
    simp only [go, hf, Plan.frames, hs]
    rw [show local? #[(p.value : Value S.M)] 0 = p.value from ?_, result_primitive]
    simp only [local?, nth]
  refine (step_eq fun m d h => ?_).trans (ends rfl)
  have hd : d.frames = (Plan.gives p.value).frames := by
    obtain ⟨f, _, e⟩ := chain_on.1 (Chain.map (f := Config.frames) (fun F hF _ _ h => Moved.activations h hF) h)
    refine e.trans ?_
    show (Holds.on f (Plan.gives p.value).frames : List (Frame S.M.toSorts)) = _
    rw [← frames_on]
    exact congrArg (fun v => (Plan.gives v).frames) (primitive_on p f)
  rw [ends hd]
  refine ⟨nofun, fun r hr => ?_⟩
  rw [primitive_refs] at hr; cases hr

theorem step_none (w : World S.M S.H) : S.meaning.step (w.running []) = .stops := by
  by_cases h : S.GoesOn (w.running [])
  · rw [step_eq h]
    show goOn (keeping w.store) S.P (w.running []) = .stops
    unfold goOn
    cases isFull (w.running []) || !isSettled S.P (w.running []) <;> rfl
  · exact step_stops h

/-- What `known` says is so, for all worlds that are alike in any way in which a constant is like itself (spec 002 FR1). -/
theorem known_lawful {L : Likeness S.meaning} (hL : L.Lawful) (K : Recalls L S.memory) (self : ∀ m (p : Primitive), L.value m (p.value : Value S.M) (p.value : Value S.M)) :
    S.known.Lawful K where
  self := self
  fixed s p := primitive_on p s
  undefined := rfl
  gives {op cs c vs w} h hf := by
    refine .ends ?_ fun _ => rfl
    show S.meaning.step (w.running (op.plan vs).frames) = _
    rw [gives_plan h hf]; exact step_gives c w
  idle {op vs m u w o o'} h hw := by
    have hs : S.meaning.start op vs u = u.running (op.plan vs).frames := rfl
    rcases idle_plan h vs with ⟨p, e⟩ | e <;> rw [e] at hs
    · exact .inl ⟨_, p.value, u, m, .here, by rw [hs]; exact step_gives p u, fun _ _ => rfl, hL.refl m, hw⟩
    · exact .inr ⟨_, .here, by rw [hs]; exact step_none u⟩
  calm {op} h vs w := by
    have hs : S.meaning.start op vs w = w.running (op.plan vs).frames := rfl
    rw [hs]
    rcases idle_plan h vs with ⟨p, e⟩ | e <;> rw [e]
    · exact .ends (step_gives p w)
    · exact .stops (step_none w)
  answer h := ask_known h
  turns {op cs op' keep vs ws m u w o o'} h hf hp hw := by
    have hs : S.meaning.start op vs u = S.meaning.start op' (picks keep vs) u := congrArg (fun p => u.running (Plan.frames p)) (turn_plan h hf)
    exact ⟨m, _, 0, _, hL.refl m, .here, .here, by rw [hs]; exact K.start op' hw hp⟩

/-- What is known is right for the passes that go through the check of `Flow` (spec 002 FR1). -/
theorem known_right : S.known.Right (.equal S.meaning) S.memory := (known_lawful (Likeness.equal_lawful _) (.equal S.starts) fun _ _ => rfl).right

/-- What the rules of React ask of a pass holds of what is known, when a constant looks at nothing (spec 002 FR2). -/
theorem known_quick {A : Footing S.memory} (blind : ∀ (p : Primitive) (w : World S.M S.H), A.sees (fun _ => False) (w.running (Plan.gives p.value).frames)) : S.known.Quick A where
  gives {op cs c vs} h hf w := by
    show S.meaning.step (w.running (op.plan vs).frames) = _
    rw [gives_plan h hf]; exact step_gives c w
  blind {op cs c vs} h hf w := by
    show A.sees _ (w.running (op.plan vs).frames)
    rw [gives_plan h hf]; exact blind c w
  idle {op} h vs := by
    rcases idle_plan h vs with ⟨p, e⟩ | e
    · exact .inl ⟨p.value, fun w => by show S.meaning.step (w.running (op.plan vs).frames) = _; rw [e]; exact step_gives p w⟩
    · exact .inr fun w => by show S.meaning.step (w.running (op.plan vs).frames) = _; rw [e]; exact step_none w
  turns {op cs op' keep vs} h hf w := congrArg (fun p => w.running (Plan.frames p)) (turn_plan h hf)

/-- Somebody who takes *undefined* for true is refused. -/
example {L : Likeness S.meaning} (K : Recalls L S.memory) : ¬({ S.known with answer := fun _ _ => some true } : Known S.meaning).Lawful K := fun h => by
  have : isTrue (.undefined : Value S.M) = true := h.answer (ask := .truth) (c := .undefined) rfl
  cases this

/-- So is somebody who says that `void a` gives `a`. -/
example {L : Likeness S.meaning} (K : Recalls L S.memory) (w : World S.M S.H) :
    ¬({ S.known with gives := fun o cs => match o, cs with | .unary .void, [c] => c | _, _ => none } : Known S.meaning).Lawful K := fun h => by
  have hg := h.gives (op := .unary .void) (cs := [some .null]) (c := .null) (vs := [.null]) (w := w) rfl (.const .nil)
  have hs : S.meaning.step (S.meaning.start (.unary .void) [.null] w) = .ends (.value .undefined) w := step_gives .undefined w
  cases hg with
  | next h => rw [hs] at h; cases h
  | ends h => rw [hs] at h; cases h

end Setting

end ReactCompiler.Code
