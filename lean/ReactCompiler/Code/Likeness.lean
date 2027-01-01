import Facts.Compose
import ReactCompiler.Code.Meaning
import ReactCompiler.Code.Own
import ReactCompiler.Safe

/-!
# That nobody can tell two worlds apart

Two worlds are alike when one leads to the other in some steps, and each step puts the objects elsewhere and adds or takes away what nobody can get to (`Chain`). What the instructions do
with two such worlds is alike again (`likeness_lawful`). Behind it is lean-web-facts' theorem that every step of the machine is the same wherever the objects are (`Facts.step_goes`).
-/

namespace ReactCompiler.Code

open Ecma Ecma.Machine Facts

/-! ## Chains -/

section
variable {M : Model} {α β : Type} {R : Filling M.toSorts → α → α → Prop} {Q : Filling M.toSorts → β → β → Prop}

theorem Chain.map {f : α → β} (h : ∀ F, F.Pure → ∀ a b, R F a b → Q F (f a) (f b)) : ∀ {m a b}, Chain R m a b → Chain Q m (f a) (f b)
  | [], _, _, e => congrArg f e
  | ⟨F, hF, d⟩ :: _, _, _, ⟨b, hb, hc⟩ => ⟨f b, by cases d <;> exact h F hF _ _ hb, hc.map h⟩

/-- Two things at once. -/
theorem Chain.and : ∀ {m} {a a' : α} {b b' : β}, Chain R m a a' → Chain Q m b b' → Chain (fun F (p q : α × β) => R F p.1 q.1 ∧ Q F p.2 q.2) m (a, b) (a', b')
  | [], _, _, _, _, e, e' => by cases e; cases e'; rfl
  | ⟨_, _, d⟩ :: _, _, _, _, _, ⟨x, hx, hs⟩, ⟨y, hy, hs'⟩ => ⟨(x, y), by cases d <;> exact ⟨hx, hy⟩, hs.and hs'⟩

theorem Chain.append : ∀ {m n} {a b c : α}, Chain R m a b → Chain R n b c → Chain R (m ++ n) a c
  | [], _, _, _, _, e, h => by cases e; exact h
  | _ :: _, _, _, _, _, ⟨x, hx, hs⟩, h => ⟨x, hx, hs.append h⟩

/-- Some values, one by one. -/
theorem Chain.pairs {f : Filling M.toSorts → α → α} : ∀ {m} {as bs : List α}, Chain (fun F as bs => bs = as.map (f F)) m as bs ↔ Pairs (Chain (fun F a b => b = f F a) m) as bs
  | [], as, bs => ⟨fun e => by cases e; exact Pairs.refl (fun _ => rfl) as, fun h => by
      induction h with
      | nil => rfl
      | cons h _ ih => exact (List.cons.injEq _ _ _ _).mpr ⟨h, ih⟩⟩
  | ⟨F, hF, true⟩ :: m, as, cs => by
    constructor
    · rintro ⟨bs, e, hs⟩
      change bs = as.map (f F) at e
      subst e
      have := Chain.pairs.1 hs
      clear hs
      induction as generalizing cs with
      | nil => cases this; exact .nil
      | cons a as ih => cases this with | cons h hs => exact .cons ⟨f F a, rfl, h⟩ (ih _ hs)
    · intro h
      refine ⟨as.map (f F), rfl, Chain.pairs.2 ?_⟩
      induction h with
      | nil => exact .nil
      | cons h _ ih => obtain ⟨b, e, h⟩ := h; have e : b = _ := e; subst e; exact .cons h ih
  | ⟨F, hF, false⟩ :: m, as, cs => by
    constructor
    · rintro ⟨bs, e, hs⟩
      change as = bs.map (f F) at e
      subst e
      have := Chain.pairs.1 hs
      clear hs
      induction bs generalizing cs with
      | nil => cases this; exact .nil
      | cons b bs ih => cases this with | cons h hs => exact .cons ⟨b, rfl, h⟩ (ih _ hs)
    · intro h
      have : ∃ bs, as = bs.map (f F) ∧ Pairs (Chain (fun F a b => b = f F a) m) bs cs := by
        induction h with
        | nil => exact ⟨[], rfl, .nil⟩
        | cons h _ ih =>
          obtain ⟨b, e, h⟩ := h
          have e : _ = f F b := e
          obtain ⟨bs, rfl, hs⟩ := ih
          exact ⟨b :: bs, by rw [e, List.map_cons], .cons h hs⟩
      obtain ⟨bs, e, hs⟩ := this
      exact ⟨bs, e, Chain.pairs.2 hs⟩

end

/-! ## What an instruction begins with -/

section
variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

def Plan.on (F : Filling M.toSorts) : Plan M → Plan M
  | .runs alg args => .runs alg (args.map F.val)
  | .gives v => .gives (F.val v)
  | .stops => .stops

theorem value_on (p : Primitive) : F.val (Primitive.value (M := M) p) = p.value := by
  cases p with
  | number x => cases x with
    | infinity n => cases n <;> rfl
    | _ => rfl
  | _ => rfl

theorem key_on (p : Property) : F.val (p.value (M := M)) = p.value ∧ F.val (p.key (M := M)) = p.key := by cases p <;> exact ⟨rfl, rfl⟩

theorem member_on (m : Member) : F.val (m.kind (M := M)) = m.kind ∧ F.val (m.name (M := M)) = m.name := by
  cases m <;> exact ⟨rfl, by first | rfl | exact (key_on _).2⟩

theorem list_on {α : Type} {f : α → Value M} (h : ∀ a, F.val (f a) = f a) (as : List α) : (as.map f).map F.val = as.map f := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => h a

/-- Several values as one argument. -/
theorem rest_on (vs : List (Value M)) : F.val (.rest vs) = .rest (vs.map F.val) := by rw [Filling.val, F.vals_eq]

theorem item_on (i : Item) : F.val (i.kind (M := M)) = i.kind := by cases i <;> rfl

theorem binary_on (o : BinaryOperator) (a b : Value M) : o.plan (F.val a) (F.val b) = (o.plan a b).on F := by cases o <;> rfl

theorem unary_on (o : UnaryOperator) (a : Value M) : o.plan (F.val a) = (o.plan a).on F := by cases o <;> rfl

theorem members_on (ms : List Member) : (members (M := M) ms).map F.val = members ms := by
  simp only [members, List.map_cons, List.map_nil, rest_on, list_on fun m => (member_on m).1, list_on fun m => (member_on m).2]

theorem props_on (ms : List Member) (key : Bool) (vs : List (Value M)) : props ms key (vs.map F.val) = (props ms key vs).map F.val := by
  cases key <;>
    simp only [props, List.map_append, members_on, List.map_cons, List.map_nil, rest_on, List.map_drop, List.length_map, List.map_dropLast]

theorem jsx_on (f type : Value M) (ms : Option (List Member)) (key : Bool) (vs : List (Value M)) :
    jsxPlan (F.val f) (F.val type) ms key (vs.map F.val) = (jsxPlan f type ms key vs).on F := by
  cases ms with
  | some ms => simp only [jsxPlan, Plan.on, List.map_cons, props_on]
  | none => cases key <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

theorem shape_on (fn : Fn) (s : FunctionShape) (isMethod : Bool) (vs : List (Value M)) : s.plan fn isMethod (vs.map F.val) = (s.plan fn isMethod vs).on F := by
  simp only [FunctionShape.plan, Plan.on, List.map_cons, List.map_nil, Called.code, Filling.val, Filling.vals, F.vals_eq]
  cases isMethod <;> rfl

theorem plan_on (op : Op) (vs : List (Value M)) : op.plan (vs.map F.val) = (op.plan vs).on F := by
  have items (is : List Item) := list_on (F := F) (fun i : Item => item_on (M := M) i) is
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
  | jsx tag ms key =>
    cases tag with
    | builtin name => cases vs with
      | nil => rfl
      | cons f vs => exact jsx_on f (Code.text (.ofString name)) ms key vs
    | value => rcases vs with _ | ⟨f, _ | ⟨tag, vs⟩⟩ <;> first | rfl | exact jsx_on f tag ms key vs
  | jsxFragment ms key => rcases vs with _ | ⟨f, _ | ⟨tag, vs⟩⟩ <;> first | rfl | exact jsx_on f tag (some ms) key vs
  | extend ms => cases vs with
    | nil => rfl
    | cons o vs => simp only [List.map_cons, Op.plan, Plan.on, List.cons_append, List.map_append, members_on, List.map_nil, rest_on]
  | object ms => simp only [Op.plan, Plan.on, List.map_append, members_on, List.map_cons, List.map_nil, rest_on]
  | array is => simp only [Op.plan, Plan.on, List.map_cons, List.map_nil, rest_on, items]
  | propertyLoad p | propertyDelete p => rcases vs with _ | ⟨a, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, (key_on p).1]
  | propertyStore p => rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, (key_on p).1]
  | function fn s => exact shape_on fn s false vs
  | objectMethod fn s => exact shape_on fn s true vs
  | template qs =>
    simp only [Op.plan, List.length_map]
    cases vs.length + 1 == qs.length with
    | false => rfl
    | true => cases qs.mapM Quasi.cooked with
      | none => rfl
      | some texts => simp only [Plan.on, List.map_cons, List.map_nil, rest_on, list_on (F := F) (M := M) (f := Code.text) fun _ => rfl]
  | destructure p =>
    cases p with
    | array is => rcases vs with _ | ⟨a, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, rest_on, items]
    | object names rest =>
      rcases vs with _ | ⟨a, _ | _⟩ <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, Op.plan, Plan.on, rest_on, list_on (F := F) (M := M) (f := Property.key) fun p => (key_on p).2]; rfl)
  | typeCast | computedLoad | loadForUpdate | computedStore | computedDelete | regExp | loadGlobal | storeGlobal | toText | toKey | getIterator | iteratorNext | iteratorClose | getProperties
  | nextPropertyOf | update | declareContext | loadContext | storeContext | updateContext | startMemoize | finishMemoize | metaProperty | taggedTemplate | await | debugger
  | unsupported => rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> rfl

theorem listed_moves (h : Fills M F R) (hR : R σ τ) (vs : List (Value M)) : (listed (vs.map F.val) τ).1 = F.val (listed vs σ).1 ∧ R (listed vs σ).2 (listed (vs.map F.val) τ).2 := by
  have hr : (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 := h.alloc_ref n%"List" [] hR
  exact ⟨by simp only [listed, hr, Filling.val], by simp only [listed, hr]; exact h.setElems _ vs (h.alloc n%"List" [] hR)⟩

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
      simp only [List.map_cons, rest_on, made, this.1, hl.1]
      exact ⟨trivial, this.2⟩
    | sym r => exact one (fun _ h => by cases h) fun _ h => by rw [F.val_sym (hF r)] at h; cases h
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
  | sym r => rw [F.val_sym (hF r)]; rfl
  | closure a vs =>
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, vs⟩⟩⟩
    · rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
      | math x => cases x with | int n => cases n <;> rfl | _ => rfl
      | _ => rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
      | math x => cases x with
        | int n => cases n with
          | ofNat n => cases y with
            | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
            | math y => cases y with | int m => cases m <;> rfl | _ => rfl
            | _ => rfl
          | negSucc => rfl
        | _ => rfl
      | _ => rfl
    · cases x with
      | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
      | math x => cases x with
        | int n => cases n with
          | ofNat n => cases y with
            | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
            | math y => cases y with
              | int m => cases m with
                | ofNat m => cases z with
                  | sym r => simp only [Filling.val, Filling.vals, hF r]; rfl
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
  | sym r => rw [F.val_sym (hF r)]; rfl
  | obj r => simp only [Filling.val, functionOf, h.field r _ hR, called_moves hF]
  | _ => rfl

theorem isOdd_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : isOdd τ (F.val v) = isOdd σ v := by
  cases v with
  | sym r => rw [F.val_sym (hF r)]; rfl
  | obj r => simp only [Filling.val, isOdd, h.field r _ hR, isThere_eq]
  | _ => rfl

theorem anyOdd_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (vs : List (Value M)) : (vs.map F.val).any (isOdd τ) = vs.any (isOdd σ) := by
  rw [List.any_map]; exact congrArg (vs.any ·) (funext fun v => isOdd_moves h hF hR v)

theorem together_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : together τ (F.val v) = F.val (together σ v) := by
  cases v with
  | sym r => rw [F.val_sym (hF r)]; exact (F.val_sym (hF r)).symm
  | list r => simp only [Filling.val, together, h.elems r hR, F.vals_eq]
  | _ => rfl

theorem result_moves (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : result τ (F.val v) = (result σ v).map (End.map F.val) := by
  have value (v : Value M) : (if isOdd τ (F.val v) || (match F.val v with | .rest vs => vs.any (isOdd τ) | _ => false) then none else some (.value (F.val v)) : Option (End (Value M))) =
      (if isOdd σ v || (match v with | .rest vs => vs.any (isOdd σ) | _ => false) then none else some (.value v) : Option (End (Value M))).map (End.map F.val) := by
    rw [isOdd_moves h hF hR]
    have : (match F.val v with | .rest vs => vs.any (isOdd τ) | _ => false) = (match v with | .rest vs => vs.any (isOdd σ) | _ => false) := by
      cases v with
      | sym r => rw [F.val_sym (hF r)]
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
  | sym r => rw [F.val_sym (hF r)]; exact other (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (F.val_sym (hF r)).symm
  | _ => exact other (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl

/-! ## Questions -/

theorem isTrue_moves (hF : F.Pure) (v : Value M) : isTrue (F.val v) = isTrue v := by
  cases v with
  | sym r => rw [F.val_sym (hF r)]; rfl
  | _ => rfl

theorem answer_moves (hF : F.Pure) (a : Ask) (vs : List (Value M)) : a.answer (vs.map F.val) = a.answer vs := by
  cases a with
  | always => cases vs <;> rfl
  | truth | falsehood => rcases vs with _ | ⟨v, _ | _⟩ <;> first | rfl | simp only [List.map_cons, List.map_nil, Ask.answer, isTrue_moves hF]
  | present =>
    rcases vs with _ | ⟨v, _ | _⟩ <;> first
      | rfl
      | (cases v with
         | sym r => simp only [List.map_cons, List.map_nil, F.val_sym (hF r)]; rfl
         | _ => rfl)
  | same =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | _⟩⟩ <;> first
      | rfl
      | exact compared_eq hF.knows .strict (clear_none v) (clear_none w)

theorem parts_moves (hF : F.Pure) (v : Value M) : parts (F.val v) = (parts v).map F.val := by
  cases v with
  | sym r => simp only [parts, List.map_cons, List.map_nil, F.val_sym (hF r)]
  | rest vs => exact F.vals_eq vs
  | _ => rfl

end

/-! ## Two that come to the same -/

/-- What two instructions come to goes together. Neither of them stops. -/
inductive Together {C V X : Type} (RV : V → V → Prop) (RC : C → C → Prop) : Progress C V C X Fn → Progress C V C X Fn → Prop where
  | next {c d} (h : RC c d) : Together RV RC (.next c) (.next d)
  | needs {k l} (h : ∀ x, (k x = none ∧ l x = none) ∨ ∃ c d, k x = some c ∧ l x = some d ∧ RC c d) : Together RV RC (.needs k) (.needs l)
  | calls {f vs ws c d} (ha : Pairs RV vs ws) (h : RC c d) : Together RV RC (.calls f vs c) (.calls f ws d)
  | ends {d e u w} (he : End.Alike RV d e) (h : RC u w) : Together RV RC (.ends d u) (.ends e w)

section
variable {C V X : Type} {RV SV : V → V → Prop} {RC SC : C → C → Prop}

theorem Together.self {x : Progress C V C X Fn} (hx : x ≠ .stops) : Together Eq Eq x x := by
  cases x with
  | next c => exact .next rfl
  | needs k => exact .needs fun x => by cases k x with
    | none => exact .inl ⟨rfl, rfl⟩
    | some c => exact .inr ⟨c, c, rfl, rfl, rfl⟩
  | calls f vs c => exact .calls (Pairs.refl (fun _ => rfl) vs) rfl
  | ends e c => exact .ends (End.Alike.refl (fun _ => rfl) e) rfl
  | stops => exact absurd rfl hx

theorem Together.turned {x y : Progress C V C X Fn} (h : Together RV RC x y) : Together (fun v w => RV w v) (fun c d => RC d c) y x := by
  have pairs {vs ws : List V} (h : Pairs RV vs ws) : Pairs (fun v w => RV w v) ws vs := by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  cases h with
  | next h => exact .next h
  | needs h =>
    refine .needs fun x => ?_
    rcases h x with ⟨h, h'⟩ | ⟨c, d, h, h', hc⟩
    · exact .inl ⟨h', h⟩
    · exact .inr ⟨d, c, h', h, hc⟩
  | calls ha h => exact .calls (pairs ha) h
  | ends he h => cases he with
    | value he => exact .ends (.value he) h
    | thrown he => exact .ends (.thrown he) h

theorem Together.comp {x y z : Progress C V C X Fn} (h : Together RV RC x y) (h' : Together SV SC y z) :
    Together (fun v w => ∃ u, RV v u ∧ SV u w) (fun c d => ∃ b, RC c b ∧ SC b d) x z := by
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
    | calls ha' h' => exact .calls (Pairs.trans (fun _ _ _ h h' => ⟨_, h, h'⟩) ha ha') ⟨_, h, h'⟩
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

/-- The same value, with the objects elsewhere. -/
def _root_.ReactCompiler.Code.Elsewhere {M : Model} (F : Filling M.toSorts) (v w : Value M) : Prop := w = F.val v

theorem halted_moves {c d : Config S.M S.H} (h : S.Moved F c d) : S.Moved F (halted c) (halted d) := ⟨rfl, h.context, h.agent, h.store, h.host⟩

theorem start_moves (op : Op) (vs : List (Value S.M)) {c d : Config S.M S.H} (h : S.Moved F c d) : S.Moved F ((op.plan vs).start c) ((op.plan (vs.map F.val)).start d) := by
  rw [plan_on]
  cases op.plan vs with
  | stops => exact halted_moves h
  | _ => exact ⟨by simp only [Plan.start, List.map_cons, h.frames]; rfl, h.context, h.agent, h.store, h.host⟩

theorem back_moves (e : End (Value S.M)) {c d : Config S.M S.H} (h : S.Moved F c d) : S.Moved F (comeBack e c) (comeBack (e.map F.val) d) := by
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  obtain ⟨fs', cx', ag', τ, s', k'⟩ := d
  obtain ⟨hf, hc, ha, hs, hh⟩ := h
  change fs' = fs.map F.frame at hf
  subst hf
  rcases fs with _ | ⟨f, fs⟩
  · exact ⟨rfl, hc, ha, hs, hh⟩
  · cases f with
    | resumed => exact ⟨rfl, hc, ha, hs, hh⟩
    | alg a pc L n =>
      have : completion (e.map F.val) = F.val (completion e) := by cases e <;> rfl
      simp only [comeBack, List.map_cons, Filling.frame, this, deliver_eq]
      cases deliver fs n (completion e) with
      | none => exact ⟨rfl, hc, ha, hs, hh⟩
      | some fs => exact ⟨rfl, hc, ha, hs, hh⟩

theorem goOn_moves (hF : F.Pure) {c d : Config S.M S.H} (h : S.Moved F c d) (hc : goOn S.P c ≠ .stops) (hd : goOn S.P d ≠ .stops) :
    Together (Elsewhere F) (S.Moved F) (goOn S.P c) (goOn S.P d) := by
  have full : isFull d = isFull c := by
    unfold isFull; rw [h.context, contextDepth_eq (S.fills F) hF.knows h.store]
  unfold goOn at hc hd ⊢
  rw [full] at hd ⊢
  cases hf : isFull c with
  | true => rw [hf] at hc; exact absurd rfl hc
  | false =>
    rw [hf] at hc hd
    have hg := step_goes (K := Knowledge.nothing) S.P (S.fills F) hF.knows (S.blind F hF) (fun _ h => h) h
    have own : Knowledge.nothing.step S.P S.H d = Machine.step S.P S.H d := by
      rcases step_own (P := S.P) d with ⟨why, x, e⟩ | e
      · simp only [e] at hd; exact absurd rfl hd
      · exact e
    rw [← own] at hg
    simp only
    cases hx : Knowledge.nothing.step S.P S.H c with
    | next x => obtain ⟨y, hy, hu⟩ := hg.next x hx; rw [hy]; exact .next hu
    | needs x k =>
      obtain ⟨y, l, hy, hu⟩ := hg.needs x k hx
      rw [hy]
      exact .needs fun ch => hu ch ch rfl
    | done v x => obtain ⟨y, hy, hu⟩ := hg.done v x hx; rw [hy]; exact .ends (.value rfl) hu
    | stop why x => rw [hx] at hc; exact absurd rfl hc

theorem go_moves (hF : F.Pure) {c d : Config S.M S.H} (h : S.Moved F c d) (hc : go S.P c ≠ .stops) (hd : go S.P d ≠ .stops) :
    Together (Elsewhere F) (S.Moved F) (go S.P c) (go S.P d) := by
  have other (ec : go S.P c = goOn S.P c) (ed : go S.P d = goOn S.P d) : Together (Elsewhere F) (S.Moved F) (go S.P c) (go S.P d) := by
    rw [ec] at hc ⊢; rw [ed] at hd ⊢; exact goOn_moves hF h hc hd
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
        | some e => exact .ends (by cases e <;> first | exact .value rfl | exact .thrown rfl) ⟨rfl, hx, ha, hs, hh⟩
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
            simp only [Option.map_some, Filling.val, Called.on, hk.elems l hs, ← List.map_append, anyOdd_moves hk hF hs] at hc ⊢
            cases hb : (q.captured ++ S.M.elems σ l).any (isOdd σ) with
            | true => rw [hb] at hc; exact absurd rfl hc
            | false => exact .calls (by
                generalize q.captured ++ S.M.elems σ l = vs
                induction vs with
                | nil => exact .nil
                | cons v vs ih => exact .cons rfl ih) h
          | _ => rw [hl] at hc; exact absurd rfl hc
      | text =>
        cases hq : functionOf σ (local? L 0) with
        | none =>
          rw [hq] at called
          exact other (by simp only [go, hp, hq]) (by simp only [go, List.map_cons, Filling.frame, hp, F.local?_locals, called]; rfl)
        | some q => simp only [go, hp, hq] at hc; exact absurd rfl hc

/-! ## All together -/

theorem chain_moves : ∀ {m : List (Link S.M)} {c d : Config S.M S.H}, Chain S.Moved m c d → S.GoesOn c → Together (Chain Elsewhere m) (Chain S.Moved m) (go S.P c) (go S.P d)
  | [], c, _, h, hc => by cases h; exact Together.self (hc [] c rfl)
  | l :: m, c, e, ⟨d, hl, hs⟩, hc => by
    have hc₀ := hc [] c rfl
    have hd : S.GoesOn d := fun n x hx => hc (l :: n) x ⟨d, hl, hx⟩
    have hd₀ := hd [] d rfl
    have ih := chain_moves hs hd
    obtain ⟨F, hF, b⟩ := l
    cases b with
    | true => exact (go_moves hF hl hc₀ hd₀).comp ih
    | false => exact (go_moves hF hl hd₀ hc₀).turned.comp ih

variable (S) in
/-- spec 001 FR2: nobody can tell two worlds of JavaScript apart that differ only in where the objects are, and in what nobody can get to. -/
def likeness : Likeness S.meaning where
  Match := List (Link S.M)
  later := Eq
  value := Chain Elsewhere
  world := Chain S.Moved
  going := Chain S.Moved
  -- It waits in the world that it gave to the function, and that one comes back with the result.
  waiting _ _ _ := True
  asks := Chain S.Moved
  leaves := Chain S.Moved

theorem step_eq {c : Config S.M S.H} (h : S.GoesOn c) : S.meaning.step c = go S.P c := ite_eq_left h

theorem step_stops {c : Config S.M S.H} (h : ¬S.GoesOn c) : S.meaning.step c = .stops := ite_eq_right h

theorem going_steps {m : List (Link S.M)} {c d : Config S.M S.H} (h : Chain S.Moved m c d) : S.likeness.Steps m c d (S.meaning.step c) (S.meaning.step d) := by
  by_cases hc : S.GoesOn c
  · have hd : S.GoesOn d := fun n x hx => hc (m ++ n) x (h.append hx)
    rw [step_eq hc, step_eq hd]
    have := chain_moves h hc
    revert this
    generalize go S.P c = x, go S.P d = y
    intro ht
    cases ht with
    | next h => exact .next (L := S.likeness) (n := m) rfl h
    | needs h =>
      refine .needs (L := S.likeness) fun x => ?_
      rcases h x with h | ⟨c, d, h, h', hc⟩
      · exact .inl h
      · exact .inr ⟨m, c, d, h, h', rfl, hc⟩
    | calls ha h => exact .calls (L := S.likeness) (n := m) rfl ha h trivial
    | ends he h => exact .ends (L := S.likeness) (n := m) rfl he h
  · rw [step_stops hc]; exact .stops

/-- The instructions can't tell either. -/
theorem likeness_lawful : S.likeness.Lawful where
  refl _ := rfl
  trans h h' := Eq.trans h h'
  value_later h hv := by cases h; exact hv
  waiting_later _ _ := trivial
  self _ := ⟨[], rfl⟩
  going_asks h := h
  asks_same {m g h k l} ha hk hl x := by
    have := going_steps ha
    rw [hk, hl] at this
    cases this with
    | needs h => rcases h x with ⟨h, h'⟩ | ⟨_, _, _, h, h', _⟩ <;> simp only [h, h', reduceCtorEq]
  world_leaves h := h
  comp {m n s t u} h h' := by
    refine ⟨List.append m n, ?_⟩
    cases h with
    | waits h => cases h' with | waits h' => exact .waits (L := S.likeness) (Chain.append h h')
    | ended he hw => cases h' with
      | ended he' hw' =>
        refine .ended (L := S.likeness) ?_ (Chain.append hw hw')
        cases he with
        | value he => cases he' with | value he' => exact .value (Chain.append he he')
        | thrown he => cases he' with | thrown he' => exact .thrown (Chain.append he he')
  answer {m vs ws} a h := by
    have := Chain.map (Q := fun _ => Eq) (f := a.answer) (fun F hF vs ws e => by cases e; exact (answer_moves hF a _).symm) (Chain.pairs.2 h)
    have same : ∀ {m : List (Link S.M)} {a b : Bool}, Chain (fun _ => Eq) m a b → a = b := by
      intro m
      induction m with
      | nil => exact fun h => h
      | cons l m ih =>
        rintro a b ⟨c, hl, h⟩
        rw [← ih h]
        obtain ⟨_, _, d⟩ := l
        cases d
        · exact Eq.symm hl
        · exact hl
    exact same this
  undefined m := by
    induction m with
    | nil => rfl
    | cons l m ih => exact ⟨.undefined, by obtain ⟨_, _, d⟩ := l; cases d <;> rfl, ih⟩
  parts {m v w} h := by
    have : Chain (fun F vs ws => ws = vs.map F.val) m (parts v) (parts w) := Chain.map (fun F hF v w e => by cases e; exact parts_moves hF _) h
    exact Chain.pairs.1 this
  start op ha hw := Chain.map (f := fun p : List (Value S.M) × Config S.M S.H => (op.plan p.1).start p.2)
    (fun _ _ p q ⟨e, h⟩ => by obtain ⟨vs, c⟩ := p; obtain ⟨ws, d⟩ := q; change ws = _ at e; subst e; exact start_moves op vs h) ((Chain.pairs.2 ha).and hw)
  step := going_steps
  back {m g h d e u w} _ he hw := by
    cases he with
    | value he =>
      exact Chain.map (f := fun p : Value S.M × Config S.M S.H => comeBack (.value p.1) p.2)
        (fun _ _ p q ⟨e, h⟩ => by obtain ⟨v, c⟩ := p; obtain ⟨w, d⟩ := q; change w = _ at e; subst e; exact back_moves (.value v) h) (Chain.and he hw)
    | thrown he =>
      exact Chain.map (f := fun p : Value S.M × Config S.M S.H => comeBack (.thrown p.1) p.2)
        (fun _ _ p q ⟨e, h⟩ => by obtain ⟨v, c⟩ := p; obtain ⟨w, d⟩ := q; change w = _ at e; subst e; exact back_moves (.thrown v) h) (Chain.and he hw)

/-- What ended is like itself. -/
theorem ended_self (e : End (Value S.M)) (w : Config S.M S.H) : ∃ m, S.likeness.Sees m (.ended e w) (.ended e w) :=
  ⟨[], .ended (L := S.likeness) (End.Alike.refl (fun _ => rfl) e) rfl⟩

end Setting

end ReactCompiler.Code
