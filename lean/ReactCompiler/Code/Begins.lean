import ReactCompiler.Code.Meaning

/-!
# The same instruction with other objects

How an instruction begins, how it comes back, and what a question is answered don't depend on which objects the operands are: with others in their place the same comes out, with these in it.
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts Facts.Memory

section
variable {M : Model} {s : Ref → Ref}

/-! ## The plan -/

def Plan.on (s : Ref → Ref) : Plan M → Plan M
  | .runs alg args => .runs alg (args.map (onVal s))
  | .gives v => .gives (onVal s v)
  | .stops => .stops

theorem value_on (p : Primitive) : onVal s (Primitive.value (M := M) p) = p.value := by
  cases p with
  | number x => cases x with
    | infinity n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem key_on (p : Property) : onVal s (p.value (M := M)) = p.value ∧ onVal s (p.key (M := M)) = p.key := by cases p <;> exact ⟨rfl, rfl⟩

theorem member_on (m : Member) : onVal s (m.kind (M := M)) = m.kind ∧ onVal s (m.name (M := M)) = m.name := by
  cases m <;> exact ⟨rfl, by first | rfl | exact (key_on _).2⟩

theorem list_on {α : Type} {f : α → Value M} (h : ∀ a, onVal s (f a) = f a) (as : List α) : (as.map f).map (onVal s) = as.map f := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => h a

/-- Several values as one argument. -/
theorem rest_on (vs : List (Value M)) : onVal s (.rest vs) = .rest (vs.map (onVal s)) := by rw [onVal, onVals_eq]

theorem item_on (i : Item) : onVal s (i.kind (M := M)) = i.kind := by cases i <;> rfl

theorem binary_on (o : BinaryOperator) (a b : Value M) : o.plan (onVal s a) (onVal s b) = (o.plan a b).on s := by cases o <;> rfl

theorem unary_on (o : UnaryOperator) (a : Value M) : o.plan (onVal s a) = (o.plan a).on s := by cases o <;> rfl

theorem members_on (ms : List Member) : (members (M := M) ms).map (onVal s) = members ms := by
  simp only [members, List.map_cons, List.map_nil, rest_on, list_on fun m => (member_on m).1, list_on fun m => (member_on m).2]

theorem props_on (ms : List Member) (more : Nat) (vs : List (Value M)) : props ms more (vs.map (onVal s)) = (props ms more vs).map (onVal s) := by
  simp only [props, List.map_append, members_on, List.map_cons, List.map_nil, rest_on, List.map_drop, List.length_map, List.map_take]

theorem jsx_on (name : String) (type : Value M) (ms : Option (List Member)) (more : Nat) (vs : List (Value M)) :
    jsxPlan name (onVal s type) more ms (vs.map (onVal s)) = (jsxPlan name type more ms vs).on s := by
  cases ms with
  | some ms => simp only [jsxPlan, Plan.on, List.map_cons, props_on]; rfl
  | none => cases vs with
    | nil => rfl
    | cons o vs => simp only [jsxPlan, Plan.on, List.map_cons, List.map_nil, rest_on]; rfl

theorem shape_on (fn : Fn) (f : FunctionShape) (isMethod : Bool) (vs : List (Value M)) : f.plan fn isMethod (vs.map (onVal s)) = (f.plan fn isMethod vs).on s := by
  simp only [FunctionShape.plan, Plan.on, List.map_cons, List.map_nil, Called.code, onVal, onVals, onVals_eq]
  cases isMethod <;> rfl

theorem plan_on (op : Op) (vs : List (Value M)) : op.plan (vs.map (onVal s)) = (op.plan vs).on s := by
  have items (is : List Item) := list_on (s := s) (fun i : Item => item_on (M := M) i) is
  cases op with
  | primitive p => cases vs with
    | nil => simp only [List.map_nil, Op.plan, Plan.on, value_on]
    | cons => rfl
  | jsxText t => cases vs <;> rfl
  | binary o => rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | rfl | exact binary_on o a b
  | unary o => rcases vs with _ | ⟨a, _ | _⟩ <;> first | rfl | exact unary_on o a
  | call is => cases vs with
    | nil => rfl
    | cons f vs =>
      simp only [List.map_cons, Op.plan]
      cases isPlain is <;> simp only [Plan.on, List.map_cons, List.map_nil, rest_on, items] <;> rfl
  | methodCall is =>
    rcases vs with _ | ⟨o, _ | ⟨f, vs⟩⟩
    · rfl
    · rfl
    · simp only [List.map_cons, Op.plan]
      cases isPlain is <;> simp only [Plan.on, List.map_cons, List.map_nil, rest_on, items]
  | new is => cases vs with
    | nil => rfl
    | cons f vs =>
      simp only [List.map_cons, Op.plan]
      cases isPlain is <;> simp only [Plan.on, List.map_cons, List.map_nil, rest_on, items]
  | jsx via tag ms more =>
    cases tag with
    | builtin name => exact jsx_on via.name (Code.text (.ofString name)) ms more vs
    | value => cases vs with
      | nil => rfl
      | cons tag vs => exact jsx_on via.name tag ms more vs
  | jsxFragment via fragment ms more => simp only [Op.plan, Plan.on, List.map_cons, props_on]; rfl
  | extend ms => cases vs with
    | nil => rfl
    | cons o vs => simp only [List.map_cons, Op.plan, Plan.on, List.cons_append, List.map_append, members_on, List.map_nil, rest_on]
  | object ms => simp only [Op.plan, Plan.on, List.map_append, members_on, List.map_cons, List.map_nil, rest_on]
  | array is => simp only [Op.plan, Plan.on, List.map_cons, List.map_nil, rest_on, items]
  | propertyLoad p | propertyDelete p => rcases vs with _ | ⟨a, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, (key_on p).1]
  | propertyStore p => rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, (key_on p).1]
  | function fn f => exact shape_on fn f false vs
  | objectMethod fn f => exact shape_on fn f true vs
  | template qs =>
    simp only [Op.plan, List.length_map]
    cases vs.length + 1 == qs.length with
    | false => rfl
    | true => cases qs.mapM Quasi.cooked with
      | none => rfl
      | some texts => simp only [Plan.on, List.map_cons, List.map_nil, rest_on, list_on (s := s) (M := M) (f := Code.text) fun _ => rfl]
  | destructure p =>
    cases p with
    | array is => rcases vs with _ | ⟨a, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, rest_on, items]
    | object names rest =>
      rcases vs with _ | ⟨a, _ | _⟩ <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, rest_on, list_on (s := s) (M := M) (f := Property.key) fun p => (key_on p).2]; rfl)
  | typeCast | computedLoad | loadForUpdate | computedStore | computedDelete | regExp | loadGlobal | storeGlobal | toText | toKey | getIterator | iteratorNext | iteratorClose
  | getProperties | nextPropertyOf | update | declareContext | loadContext | storeContext | updateContext | startMemoize | finishMemoize | metaProperty | taggedTemplate | await
  | debugger | unsupported => rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> rfl

theorem frames_on (p : Plan M) : (p.on s).frames = Holds.on s p.frames := by cases p <;> rfl

/-- The activations that an instruction begins with, when others are in the place of its operands. -/
theorem start_on (s : Ref → Ref) (op : Op) (vs : List (Value M)) : (op.plan (vs.map (onVal s))).frames = Holds.on s (op.plan vs).frames := by rw [plan_on, frames_on]

/-- The operands are all that an instruction begins with. -/
theorem plan_refs (op : Op) (vs : List (Value M)) : ∀ r ∈ Holds.refs (op.plan vs).frames, r ∈ Holds.refs vs := by
  classical
  intro r hr
  refine Classical.byContradiction fun hn => ?_
  -- With another object in its place nothing would change.
  have h₁ : ∀ s : Ref → Ref, (∀ t ∈ Holds.refs vs, s t = t) → Holds.on s (op.plan vs).frames = (op.plan vs).frames := fun s hs => by
    rw [← frames_on, ← plan_on, show vs.map (onVal s) = vs from Holds.on_same hs]
  have := Holds.eq_of_on ((h₁ (fun t => if t ∈ Holds.refs vs then t else t + 1) fun t ht => ite_eq_left ht).trans (Holds.on_id _).symm) r hr
  simp only [hn, if_false, id] at this
  exact absurd this (Nat.succ_ne_self r)

/-! ## Coming back -/

theorem setLocal_on (L : Array (Value M)) (i : Nat) (v : Value M) : setLocal ⟨L.toList.map (onVal s)⟩ i (onVal s v) = ⟨(setLocal L i v).toList.map (onVal s)⟩ := by
  have : ∀ (vs : List (Value M)) (i : Nat), setNth (onVal s v) (vs.map (onVal s)) i = (setNth v vs i).map (onVal s) := by
    intro vs
    induction vs with
    | nil => intro i; rfl
    | cons w vs ih => intro i; cases i with
      | zero => rfl
      | succ i => simp only [List.map_cons, setNth, ih]
  exact congrArg Array.mk (this L.toList i)

theorem deliver_on (v : Value M) : ∀ (fs : List (Frame M.toSorts)) (d : Nat), deliver (Holds.on s fs) d (onVal s v) = (deliver fs d v).map (Holds.on s)
  | [], _ => rfl
  | .alg id pc L e :: fs, d => by
    show some (Frame.alg id pc (setLocal ⟨L.toList.map (onVal s)⟩ d (onVal s v)) e :: Holds.on s fs) = _
    rw [setLocal_on]; rfl
  | .resumed _ e :: fs, _ => deliver_on v fs e

instance {V : Type} [Holds V] : Holds (End V) where
  on s e := e.map (Holds.on s)
  refs e := match e with | .value v | .thrown v => Holds.refs v
  on_id e := by cases e <;> simp only [End.map, Holds.on_id]
  on_on s t e := by cases e <;> simp only [End.map, Holds.on_on]
  on_congr {s t e} h := by cases e <;> exact congrArg _ (Holds.on_congr h)
  refs_on s e := by cases e <;> exact Holds.refs_on s _

theorem comeBack_on (e : End (Value M)) (fs : List (Frame M.toSorts)) : comeBack (Holds.on s e) (Holds.on s fs) = Holds.on s (comeBack e fs) := by
  have he : completion (Holds.on s e) = onVal s (completion e) := by cases e <;> rfl
  cases fs with
  | nil => rfl
  | cons f fs => cases f with
    | resumed => rfl
    | alg id pc L d =>
      show (deliver (Holds.on s fs) d (completion (Holds.on s e))).getD [] = _
      rw [he, deliver_on]
      show _ = Holds.on s ((deliver fs d (completion e)).getD [])
      cases deliver fs d (completion e) <;> rfl

theorem comeBack_refs (e : End (Value M)) (fs : List (Frame M.toSorts)) : ∀ r ∈ Holds.refs (comeBack e fs), r ∈ Holds.refs e ∨ r ∈ Holds.refs fs := by
  classical
  intro r hr
  refine Classical.byContradiction fun hn => ?_
  have h₁ : ∀ s : Ref → Ref, (∀ t, t ∈ Holds.refs e ∨ t ∈ Holds.refs fs → s t = t) → Holds.on s (comeBack e fs) = comeBack e fs := fun s hs => by
    rw [← comeBack_on, Holds.on_same fun t ht => hs t (.inl ht), Holds.on_same fun t ht => hs t (.inr ht)]
  have := Holds.eq_of_on ((h₁ (fun t => if t ∈ Holds.refs e ∨ t ∈ Holds.refs fs then t else t + 1) fun t ht => ite_eq_left ht).trans (Holds.on_id _).symm) r hr
  simp only [hn, if_false, id] at this
  exact absurd this (Nat.succ_ne_self r)

/-! ## Questions -/

theorem isTrue_on (v : Value M) : isTrue (onVal s v) = isTrue v := by cases v <;> rfl

/-- Two values are the same wherever their objects are, when two objects stay two. -/
theorem compared_on (how : Sameness) (v w : Value M) (h : ∀ r ∈ v.refs, ∀ t ∈ w.refs, s r = s t → r = t) : compared how (onVal s v) (onVal s w) = compared how v w := by
  have beq {r t : Ref} (h : s r = s t → r = t) : Nat.beq (s r) (s t) = Nat.beq r t := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact ⟨h, congrArg s⟩
  cases v <;> cases w <;> first
    | rfl
    | (rename_i r t
       have := beq (h r (List.mem_cons_self ..) t (List.mem_cons_self ..))
       cases how <;> first | rfl | exact congrArg (true && ·) this)

theorem answer_on (a : Ask) (vs : List (Value M)) (h : ∀ r ∈ Holds.refs vs, ∀ t ∈ Holds.refs vs, s r = s t → r = t) : a.answer (vs.map (onVal s)) = a.answer vs := by
  cases a with
  | always => cases vs <;> rfl
  | truth | falsehood => rcases vs with _ | ⟨v, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Ask.answer, isTrue_on]
  | present => rcases vs with _ | ⟨v, _ | _⟩ <;> first | rfl | (cases v <;> rfl)
  | same =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | _⟩⟩ <;> first
      | rfl
      | exact compared_on .strict v w fun r hr t ht => h r (List.mem_append_left _ hr) t (List.mem_append_right _ (List.mem_append_left _ ht))

theorem parts_on (v : Value M) : parts (onVal s v) = (parts v).map (onVal s) := by
  cases v with
  | rest vs => exact onVals_eq s vs
  | _ => rfl

theorem parts_refs (v : Value M) : ∀ r ∈ Holds.refs (parts v), r ∈ v.refs := by
  cases v with
  | rest vs => exact fun r hr => mem_refs_vals.1 hr
  | _ => exact fun r hr => by simpa [parts, Holds.refs] using hr

end

end ReactCompiler.Code
