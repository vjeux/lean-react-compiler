import Std.Data.TreeMap
import ReactCompiler.Flow.Draw
import ReactCompiler.Flow.Rules

/-!
# A check that two functions do the same

Most passes only move things around: they cut blocks and put them together, give variables other names, and leave out what nobody needs. Such a pass needs no proof of its own. What it gave
is compared with what it got, here, and `Plan.simulates` says that two functions that pass do the same.

The check goes through both charts at once and notes what it knows of their variables: which one of the first function has the same value as which one of the second, and which ones are
constants. Where ways come together it arrives at an *entry*: two points with what is known there, on whatever way a run got there. The entries and the order of the steps come from a search
that nobody has to trust (`ReactCompiler.Flow.Search`).

It can also be told what each instruction is for the rules of React. Then it sees that two instructions that go together are the same thing for React, that no hook is left out, and that an
instruction that only the second function has computes a value and nothing more.
-/

namespace ReactCompiler

open Rules (Role)

variable {M : Meaning}

/-- Some values are these constants. -/
inductive Fits {C V : Type} (value : C → V) : List (Option C) → List V → Prop where
  | nil : Fits value [] []
  | any {v cs vs} (h : Fits value cs vs) : Fits value (none :: cs) (v :: vs)
  | const {c cs vs} (h : Fits value cs vs) : Fits value (some c :: cs) (value c :: vs)

/-- Those with these numbers. -/
def picks {α : Type} (keep : List Nat) (xs : List α) : List α := keep.filterMap (xs[·]?)

/-- What the passes may know of single instructions. `Code` says it for those of JavaScript, and `Known.nothing` knows nothing. There are no values in it, so that the passes and the check
can run without a meaning. -/
structure Knows (Op Ask : Type) where
  /-- Values that a program can write down. -/
  Const : Type
  [eq : DecidableEq Const]
  undefined : Const
  /-- What an instruction gives when some of its operands are constants. -/
  gives : Op → List (Option Const) → Option Const
  /-- An instruction that can be left out. -/
  idle : Op → Bool
  /-- An instruction that never throws. -/
  calm : Op → Bool
  /-- The answer for a constant. -/
  answer : Ask → Const → Option Bool
  /-- Another instruction that does the same when some of the operands are constants, and the numbers of the operands that it has. -/
  turns : Op → List (Option Const) → Option (Op × List Nat)
  /-- The instruction that gives a constant. What it gives is looked up in `gives`. -/
  literal : Const → Option Op := fun _ => none

attribute [instance] Knows.eq

/-- The same with the value of each constant. -/
structure Known (M : Meaning) extends Knows M.Op M.Ask where
  value : Const → M.Value

instance : Coe (Known M) (Knows M.Op M.Ask) := ⟨Known.toKnows⟩

/-- Nothing is known but that *undefined* is a value. -/
def Known.nothing (M : Meaning) : Known M where
  Const := Unit
  value _ := M.undefined
  undefined := ()
  gives _ _ := none
  idle _ := false
  calm _ := false
  answer _ _ := none
  turns _ _ := none

/-- An instruction comes to a value by itself, changes nothing on the way, and leaves the world `w`. -/
inductive Gives (mem : Memory M) (w : M.World) : M.Going → M.Value → Prop where
  | next {g g' v} (hs : M.step g = .next g') (hk : ∀ r, mem.cell (mem.world g') r = mem.cell (mem.world g) r) (hr : Gives mem w g' v) : Gives mem w g v
  | ends {g v} (hs : M.step g = .ends (.value v) w) (hk : ∀ r, mem.cell w r = mem.cell (mem.world g) r) : Gives mem w g v

/-- What is known is right. -/
structure Known.Lawful (N : Known M) {L : Likeness M} {mem : Memory M} (K : Recalls L mem) : Prop where
  self : ∀ m c, L.value m (N.value c) (N.value c)
  /-- There are no objects in a constant. -/
  fixed : ∀ s c, mem.onValue s (N.value c) = N.value c
  undefined : N.value N.undefined = M.undefined
  gives : ∀ {op cs c vs w}, N.gives op cs = some c → Fits N.value cs vs → Gives mem w (M.start op vs w) (N.value c)
  /-- It comes to a value by itself, or stops. What it leaves behind is garbage. -/
  idle : ∀ {op vs m u w o o'}, N.idle op = true → K.World m u w o o' →
    (∃ g v u' n, Path o (M.start op vs u) g ∧ M.step g = .ends (.value v) u' ∧ o.Keeps (mem.world g) u' ∧ L.later m n ∧ K.World n u' w o o') ∨
      ∃ g, Path o (M.start op vs u) g ∧ M.step g = .stops
  calm : ∀ {op}, N.calm op = true → ∀ vs w, ByItself (M.start op vs w)
  answer : ∀ {ask c b}, N.answer ask c = some b → M.answer ask [N.value c] = b
  /-- After some steps by themselves the two go along with each other. -/
  turns : ∀ {op cs op' keep vs ws m u w o o'}, N.turns op cs = some (op', keep) → Fits N.value cs vs → Pairs (L.value m) (picks keep vs) ws → K.World m u w o o' →
    ∃ n g k h, L.later m n ∧ Path o (M.start op vs u) g ∧ Nexts k (M.start op' ws w) h ∧ K.Going n g h o o'

theorem Known.nothing_lawful {L : Likeness M} (hL : L.Lawful) {mem : Memory M} (K : Recalls L mem) (hu : ∀ s, mem.onValue s M.undefined = M.undefined) :
    (Known.nothing M).Lawful K where
  self m _ := hL.undefined m
  fixed s _ := hu s
  undefined := rfl
  gives := nofun
  idle := nofun
  calm := nofun
  answer := nofun
  turns := nofun

/-! ## What is known of the variables -/

namespace Check

open Std (TreeMap)

/-- What is known of the value of a variable. -/
inductive Class (C : Type) where
  | const (c : C)
  /-- Variables of both functions with the same number have values that are alike. -/
  | number (n : Nat)
  /-- It has none. This is only noted of the first function, where a run stops when it uses such a variable. -/
  | nothing
deriving DecidableEq

structure Facts (C : Type) where
  left : TreeMap Nat (Class C) := {}
  right : TreeMap Nat (Class C) := {}
  /-- The first number that isn't used yet. -/
  fresh : Nat := 0

variable (L : Likeness M) (N : Known M)

/-- This is so when the first function has these variables and the second one those. It says something of a variable of the first function only when that has a value. -/
structure Holds (m : L.Match) (F : Facts N.Const) (vars vars' : Vars M) : Prop where
  same : ∀ {x y n : Nat}, F.left[x]? = some (.number n) → F.right[y]? = some (.number n) → ∀ {v}, vars x = some v → ∃ w, vars' y = some w ∧ L.value m v w
  left : ∀ {x : Nat} {c}, F.left[x]? = some (.const c) → ∀ {v}, vars x = some v → v = N.value c
  right : ∀ {y : Nat} {c}, F.right[y]? = some (.const c) → vars' y = some (N.value c)
  nothing : ∀ {x : Nat}, F.left[x]? = some .nothing → vars x = none
  freshLeft : ∀ {x n : Nat}, F.left[x]? = some (.number n) → n < F.fresh
  freshRight : ∀ {y n : Nat}, F.right[y]? = some (.number n) → n < F.fresh

section
variable {C : Type}

def Class.const? : Class C → Option C
  | .const c => some c
  | _ => none

/-- The constant that a variable of the first function has, if it has a value. -/
def Facts.leftConst (F : Facts C) (x : Nat) : Option C := F.left[x]?.bind Class.const?

def Facts.rightConst (F : Facts C) (y : Nat) : Option C := F.right[y]?.bind Class.const?

/-- The variable `x` of the first function has a value like that of `y` of the second one, if it has one. -/
def Facts.related [DecidableEq C] (F : Facts C) (x y : Nat) : Bool := match F.left[x]?, F.right[y]? with
  | some .nothing, _ => true
  | some k, some k' => k = k'
  | _, _ => false

/-- Notes what is known of a variable, or that nothing is. -/
def note (m : TreeMap Nat (Class C)) (x : Nat) : Option (Class C) → TreeMap Nat (Class C)
  | some k => m.insert x k
  | none => m.erase x

theorem note_get (m : TreeMap Nat (Class C)) (x : Nat) (k : Option (Class C)) (y : Nat) : (note m x k)[y]? = if y = x then k else m[y]? := by
  have : (x = y) = (y = x) := propext eq_comm
  cases k <;> simp only [note, TreeMap.getElem?_insert, TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq, this]

/-- What is known of a variable that gets its value from here. `un` stands for *undefined*. -/
def source (un : C) (m : TreeMap Nat (Class C)) : Chart.Source → Option (Class C)
  | .var x => m[x]?
  | .undefined => some (.const un)
  | .nothing => some .nothing

/-- After an arrow. What is known of the variables before it is in `m`. -/
def moved (un : C) (m : TreeMap Nat (Class C)) : List (Nat × Chart.Source) → TreeMap Nat (Class C)
  | [] => m
  | (x, s) :: moves => note (moved un m moves) x (source un m s)

theorem moved_get (un : C) (m : TreeMap Nat (Class C)) (moves : List (Nat × Chart.Source)) (x : Nat) :
    (moved un m moves)[x]? = match moves.lookup x with
      | some s => source un m s
      | none => m[x]? := by
  induction moves with
  | nil => rfl
  | cons move moves ih =>
    obtain ⟨z, s⟩ := move
    simp only [moved, note_get, List.lookup_cons]
    by_cases h : x = z
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h, ite_eq_right h]; exact ih

def Facts.goLeft (un : C) (moves : List (Nat × Chart.Source)) (F : Facts C) : Facts C := { F with left := moved un F.left moves }

def Facts.goRight (un : C) (moves : List (Nat × Chart.Source)) (F : Facts C) : Facts C := { F with right := moved un F.right moves }

/-- These variables get new numbers, one after the other. -/
def numbered (n : Nat) (m : TreeMap Nat (Class C)) : List Nat → TreeMap Nat (Class C)
  | [] => m
  | x :: xs => (numbered (n + 1) m xs).insert x (.number n)

theorem numbered_get {n : Nat} {m : TreeMap Nat (Class C)} {xs : List Nat} {x : Nat} {k : Class C} (h : (numbered n m xs)[x]? = some k) :
    (∃ i, xs[i]? = some x ∧ k = .number (n + i)) ∨ x ∉ xs ∧ m[x]? = some k := by
  induction xs generalizing n with
  | nil => exact .inr ⟨List.not_mem_nil, h⟩
  | cons y xs ih =>
    simp only [numbered, TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at h
    split at h
    · rename_i hy
      cases h
      exact .inl ⟨0, by simp [hy], rfl⟩
    · rename_i hy
      rcases ih h with ⟨i, hi, hk⟩ | ⟨hx, hm⟩
      · exact .inl ⟨i + 1, hi, by rw [hk]; congr 1; omega⟩
      · exact .inr ⟨by simp only [List.mem_cons, not_or]; exact ⟨fun h => hy h.symm, hx⟩, hm⟩

/-- After an instruction on both sides, which wrote these variables. -/
def Facts.wrote (xs ys : List Nat) (F : Facts C) : Facts C :=
  { left := numbered F.fresh F.left xs, right := numbered F.fresh F.right ys, fresh := F.fresh + xs.length + ys.length }

/-- Nothing is known of these variables any more. -/
def forget (m : TreeMap Nat (Class C)) : List Nat → TreeMap Nat (Class C)
  | [] => m
  | x :: xs => (forget m xs).erase x

theorem forget_get {m : TreeMap Nat (Class C)} {xs : List Nat} {x : Nat} {k : Class C} (h : (forget m xs)[x]? = some k) : x ∉ xs ∧ m[x]? = some k := by
  induction xs with
  | nil => exact ⟨List.not_mem_nil, h⟩
  | cons y xs ih =>
    simp only [forget, TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq] at h
    split at h
    · cases h
    · rename_i hy
      obtain ⟨hx, hm⟩ := ih h
      exact ⟨by simp only [List.mem_cons, not_or]; exact ⟨fun h => hy h.symm, hx⟩, hm⟩

/-- For each number in `G` what `F` says of the variables of the second function that have it. -/
def Facts.renames (F G : Facts C) : TreeMap Nat (Option (Class C)) := G.right.toList.foldl (fun m (y, k) => match k with
  | .number n => m.insert n F.right[y]?
  | _ => m) {}

/-- All that `G` says is known. -/
def Facts.implies [DecidableEq C] (F G : Facts C) : Bool :=
  let names := F.renames G
  G.right.toList.all (fun (y, k) => match k with
    | .number n => n < G.fresh && names[n]? = some F.right[y]?
    | .const c => F.right[y]? = some (.const c)
    | .nothing => true) &&
  G.left.toList.all fun (x, k) => match k with
    | .number n => n < G.fresh && (F.left[x]? = some .nothing || match names[n]? with
      | some (some k) => F.left[x]? = some k
      | some none => false
      | none => true)
    | k => F.left[x]? = some .nothing || F.left[x]? = some k

end

variable {L N} {mem : Memory M} {K : Recalls L mem} {m : L.Match} {F : Facts N.Const} {vars vars' : Vars M}

theorem Facts.leftConst_eq {x : Nat} {c : N.Const} (h : F.leftConst x = some c) : F.left[x]? = some (.const c) := by
  simp only [Facts.leftConst, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  cases k <;> cases h
  exact hk

theorem Facts.rightConst_eq {y : Nat} {c : N.Const} (h : F.rightConst y = some c) : F.right[y]? = some (.const c) := by
  simp only [Facts.rightConst, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, h⟩ := h
  cases k <;> cases h
  exact hk

theorem Holds.later (hL : L.Lawful) {n : L.Match} (h : Holds L N m F vars vars') (hm : L.later m n) : Holds L N n F vars vars' :=
  { h with same := fun hx hy _ hv => have ⟨w, hw, hl⟩ := h.same hx hy hv; ⟨w, hw, hL.value_later hm hl⟩ }

theorem Holds.swaps (hN : N.Lawful K) {n : L.Match} {s t : mem.Ref → mem.Ref} (h : Holds L N m F vars vars') (hs : Swaps L mem m n s t) :
    Holds L N n F (vars.map (mem.onValue s)) (vars'.map (mem.onValue t)) where
  same hx hy v hv := by
    obtain ⟨v, hv', rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨w, hw, hl⟩ := h.same hx hy hv'
    exact ⟨_, by simp only [Vars.map, hw, Option.map_some], hs.value hl⟩
  left hx v hv := by
    obtain ⟨v, hv', rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [h.left hx hv', hN.fixed]
  right hy := by simp only [Vars.map, h.right hy, Option.map_some, hN.fixed]
  nothing hx := by simp only [Vars.map, h.nothing hx, Option.map_none]
  freshLeft := h.freshLeft
  freshRight := h.freshRight

/-- Two variables of which the same is known have values that are alike. -/
theorem Holds.alike (hN : N.Lawful K) (h : Holds L N m F vars vars') {x y : Nat} {k : Class N.Const} (hx : F.left[x]? = some k) (hy : F.right[y]? = some k) {v : M.Value} (hv : vars x = some v) :
    ∃ w, vars' y = some w ∧ L.value m v w := by
  cases k with
  | const c =>
    have := h.left hx hv
    subst this
    exact ⟨_, h.right hy, hN.self m c⟩
  | number n => exact h.same hx hy hv
  | nothing => rw [h.nothing hx] at hv; cases hv

theorem Holds.related (hN : N.Lawful K) (h : Holds L N m F vars vars') {x y : Nat} (hr : F.related x y = true) {v : M.Value} (hv : vars x = some v) : ∃ w, vars' y = some w ∧ L.value m v w := by
  simp only [Facts.related] at hr
  split at hr
  · rename_i hx; rw [h.nothing hx] at hv; cases hv
  · rename_i k k' _ hx hy
    have := of_decide_eq_true hr
    subst this
    exact h.alike hN hx hy hv
  · cases hr

def Facts.relatedSource {C : Type} [DecidableEq C] (un : C) (F : Facts C) (s t : Chart.Source) : Bool := match source un F.left s, t with
  | some .nothing, _ => true
  | some k, .var y => F.right[y]? = some k
  | some k, .undefined => k = .const un
  | _, _ => false

theorem Holds.source (hN : N.Lawful K) (h : Holds L N m F vars vars') {s : Chart.Source} {v : M.Value} (hv : s.get vars = some v) :
    (∀ c, source N.undefined F.left s = some (.const c) → v = N.value c) ∧ source N.undefined F.left s ≠ some .nothing := by
  cases s with
  | var x => exact ⟨fun c hc => h.left hc hv, fun hx => by rw [Chart.Source.get, h.nothing hx] at hv; cases hv⟩
  | undefined => cases hv; exact ⟨fun c hc => by cases hc; exact hN.undefined.symm, nofun⟩
  | nothing => cases hv

theorem Holds.relatedSource (hN : N.Lawful K) (h : Holds L N m F vars vars') {x y : Chart.Source} (hr : F.relatedSource N.undefined x y = true) {v : M.Value} (hv : x.get vars = some v) :
    ∃ w, y.get vars' = some w ∧ L.value m v w := by
  have hs := h.source hN hv
  simp only [Facts.relatedSource] at hr
  split at hr
  · rename_i hx; exact absurd hx hs.2
  · rename_i k y _ hx
    have hy := of_decide_eq_true hr
    cases x with
    | var x => exact h.alike hN hx hy hv
    | undefined => cases hx; cases hv; exact ⟨_, h.right hy, by rw [← hN.undefined]; exact hN.self m _⟩
    | nothing => cases hv
  · rename_i k _ hx
    have := of_decide_eq_true hr
    subst this
    rw [hs.1 _ hx]
    exact ⟨_, rfl, by rw [← hN.undefined]; exact hN.self m _⟩
  · cases hr

/-- Both go the way that belongs to the same case. -/
theorem Holds.picking (hL : L.Lawful) (hN : N.Lawful K) (h : Holds L N m F vars vars') {α β : Type} {C : α → β → Prop} {ask : M.Ask} {v w : M.Value} (hv : L.value m v w)
    {arms : List (Nat × α)} {arms' : List (Nat × β)} {otherwise : α} {otherwise' : β} (hl : arms.length = arms'.length)
    (hz : ∀ p ∈ arms.zip arms', F.related p.1.1 p.2.1 = true ∧ C p.1.2 p.2.2) (hd : C otherwise otherwise') {e : α} (he : vars.pick ask v otherwise arms = some e) :
    ∃ e', vars'.pick ask w otherwise' arms' = some e' ∧ C e e' := by
  induction arms generalizing arms' with
  | nil =>
    cases arms' with
    | nil => cases he; exact ⟨_, rfl, hd⟩
    | cons => cases hl
  | cons arm arms ih =>
    cases arms' with
    | nil => cases hl
    | cons arm' arms' =>
      simp only [Vars.pick, Option.bind_eq_some_iff] at he
      obtain ⟨a, ha, he⟩ := he
      obtain ⟨hr, hc⟩ := hz (arm, arm') (by simp)
      obtain ⟨b, hb, hab⟩ := h.related hN hr ha
      have same := hL.answer ask (.cons hv (.cons hab .nil))
      simp only [Vars.pick, hb, Option.bind_some]
      split at he
      · rename_i hq
        cases he
        rw [← same, ite_eq_left hq]
        exact ⟨_, rfl, hc⟩
      · rename_i hq
        rw [← same, ite_eq_right hq]
        exact ih (Nat.succ.inj hl) (fun p hp => hz p (by simp [hp])) he

theorem Holds.implies (hN : N.Lawful K) (h : Holds L N m F vars vars') {G : Facts N.Const} (hi : F.implies G = true) : Holds L N m G vars vars' := by
  simp only [Facts.implies, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨hr, hl⟩ := hi
  have hr {y k} (hy : G.right[y]? = some k) := hr (y, k) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hy)
  have hl {x k} (hx : G.left[x]? = some k) := hl (x, k) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hx)
  refine ⟨fun {x y n} hx hy _ hv => ?_, fun {x c} hx _ hv => ?_, fun {y c} hy => ?_, fun {x} hx => ?_, fun {x n} hx => ?_, fun {y n} hy => ?_⟩
  · have hl := hl hx
    have hr := hr hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl hr
    rcases hl.2 with hx | hl
    · rw [h.nothing hx] at hv; cases hv
    · rw [hr.2] at hl
      cases hk : F.right[y]? with
      | none => rw [hk] at hl; cases hl
      | some k => rw [hk] at hl; exact h.alike hN (of_decide_eq_true hl) hk hv
  · have hl := hl hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
    rcases hl with hx | hx
    · rw [h.nothing hx] at hv; cases hv
    · exact h.left hx hv
  · exact h.right (by simpa using hr hy)
  · exact h.nothing (by simpa using hl hx)
  · have := hl hx
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true this.1
  · have := hr hy
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true this.1

/-- The first function wrote some variables, and nobody else was changed. -/
theorem Holds.forgetLeft (h : Holds L N m F vars vars') {xs : List Nat} {new : Vars M} (hn : ∀ x, x ∉ xs → new x = vars x) : Holds L N m { F with left := forget F.left xs } new vars' where
  same hx hy _ hv := have ⟨hx, hk⟩ := forget_get hx; h.same hk hy (hn _ hx ▸ hv)
  left hx _ hv := have ⟨hx, hk⟩ := forget_get hx; h.left hk (hn _ hx ▸ hv)
  right := h.right
  nothing hx := have ⟨hx, hk⟩ := forget_get hx; (hn _ hx).trans (h.nothing hk)
  freshLeft hx := h.freshLeft (forget_get hx).2
  freshRight := h.freshRight

/-- The first function wrote a constant into a variable. -/
theorem Holds.constLeft (h : Holds L N m F vars vars') {x : Nat} {c : N.Const} {v : M.Value} (hv : v = N.value c) : Holds L N m { F with left := F.left.insert x (.const c) } (vars.set x v) vars' := by
  have get {z k} (hz : (F.left.insert x (.const c))[z]? = some k) : (z = x ∧ k = .const c) ∨ z ≠ x ∧ F.left[z]? = some k := by
    simp only [TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hz
    split at hz
    · rename_i h; cases hz; exact .inl ⟨h.symm, rfl⟩
    · rename_i h; exact .inr ⟨Ne.symm h, hz⟩
  have other {z} (hz : z ≠ x) : vars.set x v z = vars z := by simp only [Vars.set, hz, ite_false]
  refine ⟨fun hx hy _ hu => ?_, fun hx _ hu => ?_, h.right, fun hx => ?_, fun hx => ?_, h.freshRight⟩ <;> rcases get hx with ⟨rfl, hk⟩ | ⟨hz, hk⟩
  · cases hk
  · exact h.same hk hy (other hz ▸ hu)
  · cases hk; simp only [Vars.set, ite_true, Option.some.injEq] at hu; exact hu ▸ hv
  · exact h.left hk (other hz ▸ hu)
  · cases hk
  · exact (other hz).trans (h.nothing hk)
  · cases hk
  · exact h.freshLeft hk

theorem Holds.constRight (h : Holds L N m F vars vars') {y : Nat} {c : N.Const} {v : M.Value} (hv : v = N.value c) : Holds L N m { F with right := F.right.insert y (.const c) } vars (vars'.set y v) := by
  have get {z k} (hz : (F.right.insert y (.const c))[z]? = some k) : (z = y ∧ k = .const c) ∨ z ≠ y ∧ F.right[z]? = some k := by
    simp only [TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hz
    split at hz
    · rename_i h; cases hz; exact .inl ⟨h.symm, rfl⟩
    · rename_i h; exact .inr ⟨Ne.symm h, hz⟩
  have other {z} (hz : z ≠ y) : vars'.set y v z = vars' z := by simp only [Vars.set, hz, ite_false]
  refine ⟨fun hx hy _ hu => ?_, h.left, fun hy => ?_, h.nothing, h.freshLeft, fun hy => ?_⟩ <;> rcases get hy with ⟨rfl, hk⟩ | ⟨hz, hk⟩
  · cases hk
  · rw [other hz]; exact h.same hx hk hu
  · cases hk; simp only [Vars.set, ite_true, hv]
  · exact (other hz).trans (h.right hk)
  · cases hk
  · exact h.freshRight hk

theorem Holds.goLeft (hN : N.Lawful K) (h : Holds L N m F vars vars') (moves : List (Nat × Chart.Source)) : Holds L N m (F.goLeft N.undefined moves) (Chart.move moves vars) vars' := by
  refine ⟨fun {x y n} hx hy _ hv => ?_, fun {x c} hx _ hv => ?_, h.right, fun {x} hx => ?_, fun {x n} hx => ?_, h.freshRight⟩ <;>
    simp only [Facts.goLeft, moved_get] at hx <;> (try simp only [Chart.move] at hv) <;> split at hx
  · rename_i s hs
    simp only [hs] at hv
    cases s with
    | var z => exact h.same hx hy hv
    | undefined | nothing => cases hx
  · rename_i hs
    simp only [hs] at hv
    exact h.same hx hy hv
  · rename_i s hs
    simp only [hs] at hv
    exact (h.source hN hv).1 c hx
  · rename_i hs
    simp only [hs] at hv
    exact h.left hx hv
  · rename_i s hs
    simp only [Chart.move, hs]
    cases s with
    | var z => exact h.nothing hx
    | undefined => cases hx
    | nothing => rfl
  · rename_i hs
    simp only [Chart.move, hs]
    exact h.nothing hx
  · rename_i s hs
    cases s with
    | var z => exact h.freshLeft hx
    | undefined | nothing => cases hx
  · exact h.freshLeft hx

theorem Holds.goRight (hN : N.Lawful K) (h : Holds L N m F vars vars') (moves : List (Nat × Chart.Source)) : Holds L N m (F.goRight N.undefined moves) vars (Chart.move moves vars') := by
  refine ⟨fun {x y n} hx hy {v} hv => ?_, h.left, fun {y c} hy => ?_, h.nothing, h.freshLeft, fun {y n} hy => ?_⟩ <;>
    simp only [Facts.goRight, moved_get] at hy <;> (try simp only [Chart.move]) <;> split at hy
  · rename_i s hs
    simp only [hs]
    cases s with
    | var z => exact h.same hx hy hv
    | undefined | nothing => cases hy
  · rename_i hs
    simp only [hs]
    exact h.same hx hy hv
  · rename_i s hs
    simp only [hs]
    cases s with
    | var z => exact h.right hy
    | undefined => cases hy; exact congrArg some hN.undefined.symm
    | nothing => cases hy
  · rename_i hs
    simp only [hs]
    exact h.right hy
  · rename_i s hs
    cases s with
    | var z => exact h.freshRight hy
    | undefined | nothing => cases hy
  · exact h.freshRight hy

theorem Holds.wrote (h : Holds L N m F vars vars') {xs ys : List Nat} {new new' : Vars M} (hn : ∀ x, x ∉ xs → new x = vars x) (hn' : ∀ y, y ∉ ys → new' y = vars' y)
    (hz : ∀ x y, (x, y) ∈ xs.zip ys → ∀ v, new x = some v → ∃ w, new' y = some w ∧ L.value m v w) : Holds L N m (F.wrote xs ys) new new' := by
  have left {x k} (hx : (F.wrote xs ys).left[x]? = some k) := numbered_get hx
  have right {y k} (hy : (F.wrote xs ys).right[y]? = some k) := numbered_get hy
  have inside {l : List Nat} {i x : Nat} (h : l[i]? = some x) : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨fun {x y n} hx hy {v} hv => ?_, fun {x c} hx {v} hv => ?_, fun {y c} hy => ?_, fun {x} hx => ?_, fun {x n} hx => ?_, fun {y n} hy => ?_⟩
  · rcases left hx with ⟨i, hi, hk⟩ | ⟨hx, hk⟩ <;> rcases right hy with ⟨j, hj, hk'⟩ | ⟨hy, hk'⟩
    · cases hk
      have : i = j := by simpa using hk'
      subst this
      exact hz x y (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zip_eq_some, hi, hj]⟩) v hv
    · cases hk; exact absurd (h.freshRight hk') (by omega)
    · cases hk'; exact absurd (h.freshLeft hk) (by omega)
    · rw [hn' _ hy]; exact h.same hk hk' (hn _ hx ▸ hv)
  · rcases left hx with ⟨_, _, hk⟩ | ⟨hx, hk⟩
    · cases hk
    · exact h.left hk (hn _ hx ▸ hv)
  · rcases right hy with ⟨_, _, hk⟩ | ⟨hy, hk⟩
    · cases hk
    · exact (hn' _ hy).trans (h.right hk)
  · rcases left hx with ⟨_, _, hk⟩ | ⟨hx, hk⟩
    · cases hk
    · exact (hn _ hx).trans (h.nothing hk)
  · simp only [Facts.wrote]
    rcases left hx with ⟨i, hi, hk⟩ | ⟨_, hk⟩
    · cases hk; have := inside hi; omega
    · have := h.freshLeft hk; omega
  · simp only [Facts.wrote]
    rcases right hy with ⟨i, hi, hk⟩ | ⟨_, hk⟩
    · cases hk; have := inside hi; omega
    · have := h.freshRight hk; omega

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (a', b') :: l, h => by
    rw [List.lookup_cons] at h
    by_cases ha : a = a'
    · subst ha; simp at h; subst h; exact List.mem_cons_self
    · rw [beq_eq_false_iff_ne.mpr ha] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem setAll_other {xs : List Nat} {vs : List M.Value} {vars : Vars M} {x : Nat} (h : x ∉ xs) : vars.setAll xs vs x = vars x := by
  induction xs generalizing vars vs with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [Vars.setAll, ih h.2, Vars.set, h.1, ite_false]

theorem finish_other {xs : List Nat} {v : M.Value} {vars : Vars M} {x : Nat} (h : x ∉ xs) : (vars.finish v xs).2 x = vars x := by
  cases xs with
  | nil => rfl
  | cons z xs => exact setAll_other h

theorem setAll_zip {R : M.Value → M.Value → Prop} {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) {vs ws : List M.Value} (hv : Pairs R vs ws) {vars vars' : Vars M} {x y : Nat}
    (h : (x, y) ∈ xs.zip ys) {v : M.Value} (hs : vars.setAll xs vs x = some v) : ∃ w, vars'.setAll ys ws y = some w ∧ R v w := by
  induction xs generalizing ys vs ws vars vars' with
  | nil => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      rw [List.nodup_cons] at hx hy
      simp only [List.zip_cons_cons, List.mem_cons] at h
      simp only [Vars.setAll] at hs ⊢
      cases h with
      | inl h =>
        cases h
        rw [setAll_other hx.1] at hs
        rw [setAll_other hy.1]
        cases hv with
        | nil => simp [Vars.set] at hs
        | cons h _ => simp only [Vars.set, ite_true, List.head?_cons, Option.some.injEq] at hs ⊢; subst hs; exact ⟨_, rfl, h⟩
      | inr h =>
        cases hv with
        | nil => exact ih hx.2 hy.2 .nil h hs
        | cons _ hv => exact ih hx.2 hy.2 hv h hs

/-- After an instruction that both ended, with values that are alike. -/
theorem Holds.finish (hL : L.Lawful) (h : Holds L N m F vars vars') {x y : Nat} {xs ys : List Nat} (hx : (x :: xs).Nodup) (hy : (y :: ys).Nodup) (hl : xs.length = ys.length)
    {v w : M.Value} (hv : L.value m v w) : Holds L N m (F.wrote (x :: xs) (y :: ys))
      ((vars.finish v xs).2.set x (vars.finish v xs).1) ((vars'.finish w ys).2.set y (vars'.finish w ys).1) := by
  rw [List.nodup_cons] at hx hy
  refine h.wrote (fun z hz => ?_) (fun z hz => ?_) fun a b hab u hu => ?_
  · simp only [List.mem_cons, not_or] at hz
    simp only [Vars.set, hz.1, ite_false, finish_other hz.2]
  · simp only [List.mem_cons, not_or] at hz
    simp only [Vars.set, hz.1, ite_false, finish_other hz.2]
  · have hp := hL.parts hv
    simp only [List.zip_cons_cons, List.mem_cons] at hab
    cases hab with
    | inl hab =>
      cases hab
      simp only [Vars.set, ite_true, Option.some.injEq] at hu ⊢
      subst hu
      refine ⟨_, rfl, ?_⟩
      cases xs with
      | nil => cases ys with
        | nil => exact hv
        | cons => cases hl
      | cons => cases ys with
        | nil => cases hl
        | cons =>
          simp only [Vars.finish]
          generalize M.parts v = vs at hp
          generalize M.parts w = ws at hp
          cases hp with
          | nil => exact hv
          | cons h _ => exact h
    | inr hab =>
      have ha : a ≠ x := fun h => hx.1 (h ▸ (List.of_mem_zip hab).1)
      have hb : b ≠ y := fun h => hy.1 (h ▸ (List.of_mem_zip hab).2)
      simp only [Vars.set, ha, hb, ite_false] at hu ⊢
      cases xs with
      | nil => cases hab
      | cons c xs => cases ys with
        | nil => cases hab
        | cons d ys =>
          refine setAll_zip hx.2 hy.2 ?_ hab hu
          generalize M.parts v = vs at hp
          generalize M.parts w = ws at hp
          cases hp with
          | nil => exact .nil
          | cons _ h => exact h

/-- After something was thrown on both sides. -/
theorem Holds.bound (h : Holds L N m F vars vars') (x y : Option Nat) {v w : M.Value} (hv : L.value m v w) :
    Holds L N m (F.wrote x.toList y.toList) (Chart.bind vars x v) (Chart.bind vars' y w) := by
  refine h.wrote (fun z hz => ?_) (fun z hz => ?_) fun a b hab u hu => ?_
  · cases x with
    | none => rfl
    | some x => simp only [Option.toList_some, List.mem_singleton] at hz; simp only [Chart.bind, Vars.set, hz, ite_false]
  · cases y with
    | none => rfl
    | some y => simp only [Option.toList_some, List.mem_singleton] at hz; simp only [Chart.bind, Vars.set, hz, ite_false]
  · cases x with
    | none => cases hab
    | some x => cases y with
      | none => cases hab
      | some y =>
        simp only [Option.toList_some, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hab
        cases hab
        simp only [Chart.bind, Vars.set, ite_true, Option.some.injEq] at hu ⊢
        subst hu
        exact ⟨_, rfl, hv⟩

/-- The variables have values that are alike, one by one. -/
def Facts.relatedAll {C : Type} [DecidableEq C] (F : Facts C) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => F.related x y && F.relatedAll xs ys
  | _, _ => false

theorem Holds.read (hN : N.Lawful K) (h : Holds L N m F vars vars') {xs ys : List Nat} (hr : F.relatedAll xs ys = true) {vs : List M.Value} (hv : vars.read xs = some vs) :
    ∃ ws, vars'.read ys = some ws ∧ Pairs (L.value m) vs ws := by
  induction xs generalizing ys vs with
  | nil =>
    cases ys with
    | nil => cases hv; exact ⟨[], rfl, .nil⟩
    | cons => cases hr
  | cons x xs ih =>
    cases ys with
    | nil => cases hr
    | cons y ys =>
      simp only [Facts.relatedAll, Bool.and_eq_true] at hr
      simp only [Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨v, hx, vs', hxs, rfl⟩ := hv
      obtain ⟨w, hw, hl⟩ := h.related hN hr.1 hx
      obtain ⟨ws, hws, hls⟩ := ih hr.2 hxs
      exact ⟨w :: ws, by simp only [Vars.read, hw, hws, Option.bind_some, Option.map_some], .cons hl hls⟩

theorem Holds.fits (h : Holds L N m F vars vars') {xs : List Nat} {vs : List M.Value} (hv : vars.read xs = some vs) : Fits N.value (xs.map F.leftConst) vs := by
  induction xs generalizing vs with
  | nil => cases hv; exact .nil
  | cons x xs ih =>
    simp only [Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨v, hx, vs', hxs, rfl⟩ := hv
    rw [List.map_cons]
    cases hl : F.leftConst x with
    | none => exact .any (ih hxs)
    | some c => rw [h.left (Facts.leftConst_eq hl) hx]; exact .const (ih hxs)

/-- The second function can read constants. -/
theorem Holds.constants (h : Holds L N m F vars vars') {ys : List Nat} (hy : ys.all (fun y => (F.rightConst y).isSome) = true) :
    ∃ ws, vars'.read ys = some ws ∧ Fits N.value (ys.map F.rightConst) ws := by
  induction ys with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hy
    obtain ⟨ws, hws, hf⟩ := ih hy.2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hy.1
    refine ⟨N.value c :: ws, by simp only [Vars.read, h.right (Facts.rightConst_eq hc), hws, Option.bind_some, Option.map_some], ?_⟩
    rw [List.map_cons, hc]
    exact .const hf

theorem read_get {vars : Vars M} {xs : List Nat} {vs : List M.Value} (h : vars.read xs = some vs) (i : Nat) : (xs[i]? = none ∧ vs[i]? = none) ∨ ∃ x v, xs[i]? = some x ∧ vs[i]? = some v ∧ vars x = some v := by
  induction xs generalizing vs i with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hx, vs', hxs, rfl⟩ := h
    cases i with
    | zero => exact .inr ⟨x, v, rfl, rfl, hx⟩
    | succ i => exact ih hxs i

theorem read_picks {vars : Vars M} {xs : List Nat} {vs : List M.Value} (h : vars.read xs = some vs) (keep : List Nat) : vars.read (picks keep xs) = some (picks keep vs) := by
  induction keep with
  | nil => rfl
  | cons i keep ih =>
    simp only [picks, List.filterMap_cons] at ih ⊢
    cases read_get h i with
    | inl hi => rw [hi.1, hi.2]; exact ih
    | inr hi =>
      obtain ⟨x, v, hx, hv, hxv⟩ := hi
      rw [hx, hv]
      simp only [Vars.read, hxv, ih, Option.bind_some, Option.map_some]

/-! ## The check -/

/-- Two points, and what is known there. -/
structure State (C P Q : Type) where
  left : P
  right : Q
  facts : Facts C

/-- Who goes on. -/
inductive Step where
  | left | right | both
  /-- This was seen before: it's the entry with this number. -/
  | arrive (entry : Nat)

/-- The two instructions do the same. `exact` says that they have to be the same one. Another one has the same first operand. -/
def Facts.fits {Op Ask : Type} [DecidableEq Op] (N : Knows Op Ask) (F : Facts N.Const) (exact : Bool) (op : Op) (args : List Nat) (op' : Op) (args' : List Nat) : Bool :=
  (op = op' && F.relatedAll args args') || !exact && match N.turns op (args.map F.leftConst) with
    | some (op'', keep) => op'' = op' && keep.head? = some 0 && F.relatedAll (picks keep args) args'
    | none => false

section
variable {Op Ask P Q : Type}

/-- Both go along their arrows. -/
def State.follow {C : Type} (un : C) (F : Facts C) (e : Chart.Edge P) (e' : Chart.Edge Q) : State C P Q := ⟨e.to, e'.to, (F.goLeft un e.moves).goRight un e'.moves⟩

variable (N : Knows Op Ask) [DecidableEq P] [DecidableEq Q] [DecidableEq Op] [DecidableEq Ask] (c : Chart Op Ask P) (d : Chart Op Ask Q) (role : P → Role) (role' : Q → Role)
variable (entries : Array (State N.Const P Q)) (next : Bool → Bool → State N.Const P Q → Step)

/-- Goes on from two points to the next entries on all ways, and looks whether both do the same. `turned` and `moved` say whether the first and the second one have done something since the
last entry: both have to, or they could go on for ever while the other one waits. -/
def check : Nat → (turned moved : Bool) → State N.Const P Q → Bool
  | 0, _, _, _ => false
  | n + 1, turned, moved, s => match next turned moved s with
    | .arrive i => turned && moved && match entries[i]? with
      | some t => s.left = t.left && s.right = t.right && s.facts.implies t.facts
      | none => false
    | .left => match c.act s.left with
      | .stops => true
      | .goes e => check n true moved ⟨e.to, s.right, s.facts.goLeft N.undefined e.moves⟩
      | .asks ask x yes no => match (s.facts.leftConst x).bind (N.answer ask) with
        | some true => check n true moved ⟨yes.to, s.right, s.facts.goLeft N.undefined yes.moves⟩
        | some false => check n true moved ⟨no.to, s.right, s.facts.goLeft N.undefined no.moves⟩
        | none => false
      | .runs op args x xs next _ => !(role s.left).isHook && match N.gives op (args.map s.facts.leftConst) with
        | some v => xs.isEmpty && check n true moved ⟨next, s.right, { s.facts with left := s.facts.left.insert x (.const v) }⟩
        | none => N.idle op && check n true moved ⟨next, s.right, { s.facts with left := forget s.facts.left (x :: xs) }⟩
      | _ => false
    | .right => match d.act s.right with
      | .goes e => check n turned true ⟨s.left, e.to, s.facts.goRight N.undefined e.moves⟩
      | .asks ask y yes no => match (s.facts.rightConst y).bind (N.answer ask) with
        | some true => check n turned true ⟨s.left, yes.to, s.facts.goRight N.undefined yes.moves⟩
        | some false => check n turned true ⟨s.left, no.to, s.facts.goRight N.undefined no.moves⟩
        | none => false
      | .runs op args y ys next _ => role' s.right = .computes && match N.gives op (args.map s.facts.rightConst) with
        | some v => args.all (fun y => (s.facts.rightConst y).isSome) && ys.isEmpty && check n turned true ⟨s.left, next, { s.facts with right := s.facts.right.insert y (.const v) }⟩
        | none => false
      | _ => false
    | .both => match c.act s.left, d.act s.right with
      | .stops, _ => true
      | .returns x, .returns y => s.facts.relatedSource N.undefined x y
      | .throws x, .throws y => s.facts.related x y
      | .goes e, .goes e' => check n true true (.follow N.undefined s.facts e e')
      | .asks ask x yes no, .asks ask' y yes' no' =>
        ask = ask' && s.facts.related x y && check n true true (.follow N.undefined s.facts yes yes') && check n true true (.follow N.undefined s.facts no no')
      | .picks ask x arms otherwise, .picks ask' y arms' otherwise' =>
        ask = ask' && s.facts.related x y && arms.length = arms'.length &&
          (arms.zip arms').all (fun (a, b) => s.facts.related a.1 b.1 && check n true true (.follow N.undefined s.facts a.2 b.2)) &&
            check n true true (.follow N.undefined s.facts otherwise otherwise')
      | .runs op args x xs next caught, .runs op' args' y ys next' caught' =>
        role s.left = role' s.right && s.facts.fits N (role s.left).isHook op args op' args' && xs.length = ys.length && (x :: xs).Nodup && (y :: ys).Nodup &&
          check n true true ⟨next, next', s.facts.wrote (x :: xs) (y :: ys)⟩ && (N.calm op || match caught, caught' with
            | none, none => true
            | some (x, e), some (y, e') => check n true true (.follow N.undefined (s.facts.wrote x.toList y.toList) e e')
            | _, _ => false)
      | _, _ => false

end

/-! ## What it says is right -/

section
variable {P Q : Type}

theorem Holds.follow (hN : N.Lawful K) (h : Holds L N m F vars vars') (e : Chart.Edge P) (e' : Chart.Edge Q) :
    Holds L N m (State.follow N.undefined F e e').facts (Chart.move e.moves vars) (Chart.move e'.moves vars') := (h.goLeft hN e.moves).goRight hN e'.moves

/-- What the check sees of the instructions is enough for `J`. -/
structure Enough (L : Likeness M) (N : Known M) (role : P → Role) (role' : Q → Role) (J : Pairing (Chart.form M P) (Chart.form M Q)) : Prop where
  gives : ∀ {p vars op cs c vs}, (role p).isHook = false → N.gives op cs = some c → Fits N.value cs vs → J.left (.inside p vars) op vs
  idle : ∀ {p vars op vs u k g v u'}, (role p).isHook = false → N.idle op = true → Nexts k (M.start op vs u) g → M.step g = .ends (.value v) u' → J.left (.inside p vars) op vs
  computes : ∀ {q vars op cs c vs}, role' q = .computes → N.gives op cs = some c → Fits N.value cs vs → J.right (.inside q vars) op vs
  same : ∀ {m p q vars vars' op vs ws}, role p = role' q → Pairs (L.value m) vs ws → J.both (.inside p vars) op vs (.inside q vars') op ws
  turns : ∀ {m p q vars vars' op cs op' keep vs ws}, role p = role' q → (role p).isHook = false → N.turns op cs = some (op', keep) → keep.head? = some 0 → Fits N.value cs vs →
    Pairs (L.value m) (picks keep vs) ws → J.both (.inside p vars) op vs (.inside q vars') op' ws

/-- It always is when nothing is asked. -/
theorem Enough.any {role : P → Role} {role' : Q → Role} : Enough L N role role' .any := ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

theorem Holds.fitting [DecidableEq M.Op] (hL : L.Lawful) (hN : N.Lawful K) {role : P → Role} {role' : Q → Role} {J : Pairing (Chart.form M P) (Chart.form M Q)} (hJ : Enough L N role role' J)
    {p : P} {q : Q} (hr : role p = role' q) (h : Holds L N m F vars vars') {op op' : M.Op} {args args' : List Nat} (hf : F.fits N.toKnows (role p).isHook op args op' args' = true) {vs : List M.Value}
    (hv : vars.read args = some vs) {u w : M.World} {o o' : Past mem} (hw : K.World m u w o o') :
    ∃ ws n g k g', vars'.read args' = some ws ∧ J.both (.inside p vars) op vs (.inside q vars') op' ws ∧ L.later m n ∧ Path o (M.start op vs u) g ∧ Nexts k (M.start op' ws w) g' ∧
      K.Going n g g' o o' := by
  simp only [Facts.fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
  cases hf with
  | inl hf =>
    obtain ⟨rfl, hrel⟩ := hf
    obtain ⟨ws, hws, hp⟩ := h.read hN hrel hv
    exact ⟨ws, m, _, _, _, hws, hJ.same hr hp, hL.refl m, .here, .here, K.start op hw hp⟩
  | inr hf =>
    obtain ⟨hh, hf⟩ := hf
    split at hf
    · rename_i op'' keep ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hk⟩, hrel⟩ := hf
      obtain ⟨ws, hws, hp⟩ := h.read hN hrel (read_picks hv keep)
      obtain ⟨n, g, k, g', hn, hg, hg', hgo⟩ := hN.turns ht (h.fits hv) hp hw
      exact ⟨ws, n, g, k, g', hws, hJ.turns hr hh ht hk (h.fits hv) hp, hn, hg, hg', hgo⟩
    · cases hf

theorem _root_.ReactCompiler.Path.nexts {o : Past mem} {g g' : M.Going} (h : Path o g g') : ∃ k, Nexts k g g' := by
  induction h with
  | here => exact ⟨0, .here⟩
  | next hs _ _ ih => exact ih.elim fun k h => ⟨k + 1, .next hs h⟩

theorem _root_.ReactCompiler.Gives.path {w : M.World} {g : M.Going} {v : M.Value} (h : Gives mem w g v) (o : Past mem) :
    ∃ k g', Path o g g' ∧ Nexts k g g' ∧ M.step g' = .ends (.value v) w ∧ o.Keeps (mem.world g') w := by
  induction h with
  | ends hs hk => exact ⟨_, _, .here, .here, hs, fun r _ => hk r⟩
  | next hs hk _ ih =>
    obtain ⟨k, g', hp, hn, hs', hk'⟩ := ih
    exact ⟨k + 1, g', .next hs (fun r _ => hk r) hp, .next hs hn, hs', hk'⟩

variable [DecidableEq P] [DecidableEq Q] [DecidableEq M.Op] [DecidableEq M.Ask] (c : Chart M.Op M.Ask P) (d : Chart M.Op M.Ask Q) (role : P → Role) (role' : Q → Role)
variable (entries : Array (State N.Const P Q)) (next : Bool → Bool → State N.Const P Q → Step) (fuel : Nat)

/-- How long the second function can go on until the first one has to do something. -/
def rank (n : Nat) (turned : Bool) : Nat := if turned then n + fuel + 1 else n

/-- The check has gone through these places. -/
inductive Reached (m : L.Match) : Nat → Chart.At M P → Chart.At M Q → Prop where
  | inside {n turned moved} {s : State N.Const P Q} {vars vars'} (hc : check N.toKnows c d role role' entries next n turned moved s = true) (h : Holds L N m s.facts vars vars') :
      Reached m (rank fuel n turned) (.inside s.left vars) (.inside s.right vars')
  | ends {r e e'} (h : End.Alike (L.value m) e e') : Reached m r (.ends e) (.ends e')

/-- Both wait for an instruction. -/
inductive Waiting (m : L.Match) (calm : Bool) : Chart.At M P → Chart.At M Q → Prop where
  | inside {p q vars vars'} {F : Facts N.Const} {op args x xs after caught op' args' y ys after' caught' n} (hp : c.act p = .runs op args x xs after caught)
      (hq : d.act q = .runs op' args' y ys after' caught') (h : Holds L N m F vars vars') (hl : xs.length = ys.length) (hx : (x :: xs).Nodup) (hy : (y :: ys).Nodup)
      (hc : check N.toKnows c d role role' entries next n true true ⟨after, after', F.wrote (x :: xs) (y :: ys)⟩ = true)
      (hh : calm = true ∨ (caught = none ∧ caught' = none) ∨ ∃ x e y e', caught = some (x, e) ∧ caught' = some (y, e') ∧
        check N.toKnows c d role role' entries next n true true (.follow N.undefined (F.wrote x.toList y.toList) e e') = true) : Waiting m calm (.inside p vars) (.inside q vars')

/-- The check has gone on from here, so both do the same from here on. -/
def Good (K : Recalls L mem) (J : Pairing (Chart.form M P) (Chart.form M Q)) (n : Nat) (turned : Bool) (s : State N.Const P Q) : Prop :=
  ∀ {m vars vars' u w o o'}, Holds L N m s.facts vars vars' → K.World m u w o o' →
    Answers K (F := Chart.form M P) (G := Chart.form M Q) J c d (Reached c d role role' entries next fuel) (Waiting c d role role' entries next) m (rank fuel n turned) (.inside s.left vars) u
      (.inside s.right vars') w o o'

variable {c d role role' entries next fuel}

theorem Reached.edge {n turned moved} {s : State N.Const P Q} (hc : check N.toKnows c d role role' entries next n turned moved s = true) (h : Holds L N m s.facts vars vars') {p q}
    (hp : p = .inside s.left vars) (hq : q = .inside s.right vars') : Reached c d role role' entries next fuel m (rank fuel n turned) p q := by
  subst hp; subst hq; exact .inside hc h

omit [DecidableEq P] [DecidableEq M.Op] [DecidableEq M.Ask] in
theorem after_value {c : Chart M.Op M.Ask P} {p : P} {vars : Vars M} {op args x xs after caught} (ha : c.act p = .runs op args x xs after caught) (v : M.Value) :
    (Chart.form M P).after c (.inside p vars) (.value v) = .inside after ((vars.finish v xs).2.set x (vars.finish v xs).1) := by simp only [Chart.form, Chart.after, ha]

omit [DecidableEq P] [DecidableEq M.Op] [DecidableEq M.Ask] in
/-- The first function runs an instruction by itself. -/
theorem alone_moves {left : (Chart.form M P).Place → M.Op → List M.Value → Prop} {c : Chart M.Op M.Ask P} {p : P} {vars : Vars M} {op args x xs after caught vs g v u u'} {o : Past mem}
    (ha : c.act p = .runs op args x xs after caught) (ht : c.turn (.inside p vars) = .runs op vs) (hj : left (.inside p vars) op vs) (hp : Path o (M.start op vs u) g)
    (hs : M.step g = .ends (.value v) u') (hk : o.Keeps (mem.world g) u') :
    Moves (F := Chart.form M P) left c o 1 (.inside p vars) u (.inside after ((vars.finish v xs).2.set x (vars.finish v xs).1)) u' :=
  .runs ht hj hp hs hk (by rw [after_value ha v]; exact .here)

omit [DecidableEq M.Op] [DecidableEq M.Ask] in
theorem finish_forgets {vars : Vars M} {v : M.Value} {x : Nat} {xs : List Nat} {z : Nat} (hz : z ∉ x :: xs) : (vars.finish v xs).2.set x (vars.finish v xs).1 z = vars z := by
  simp only [List.mem_cons, not_or] at hz
  simp only [Vars.set, hz.1, ite_false, finish_other hz.2]

theorem good_step (hL : L.Lawful) (hN : N.Lawful K) {J : Pairing (Chart.form M P) (Chart.form M Q)} (hJ : Enough L N role role' J) {n : Nat} {turned moved : Bool} {s : State N.Const P Q}
    (ih : ∀ {s}, check N.toKnows c d role role' entries next n true moved s = true → Good c d role role' entries next fuel K J n true s)
    (arrive : moved = true → ∀ {i : Nat} {t}, entries[i]? = some t → Good c d role role' entries next fuel K J fuel false t)
    (hc : check N.toKnows c d role role' entries next (n + 1) turned moved s = true) : Good c d role role' entries next fuel K J (n + 1) turned s := by
  intro m vars vars' u w o o' h hw
  have less : rank fuel n turned < rank fuel (n + 1) turned := by simp only [rank]; split <;> omega
  rw [check] at hc
  split at hc
  · -- arrive
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨ht, hm⟩, hc⟩ := hc
    split at hc
    · rename_i t hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hl, hr⟩, hf⟩ := hc
      rw [hl, hr]
      exact (arrive hm hi (h.implies hN hf) hw).mono (by simp only [rank, ht]; simp; omega)
    · cases hc
  · -- left
    split at hc
    · rename_i ha
      exact .stops .here (.inl (by simp only [Chart.form, Chart.turn, ha]))
    · rename_i e ha
      have ht : c.turn (.inside s.left vars) = .goes (e.enter vars) := by simp only [Chart.turn, ha]
      exact (ih hc (h.goLeft hN e.moves) hw).before hL (.goes ht .here) (hL.refl m)
    · rename_i ask x yes no ha
      cases hv : vars x with
      | none => exact .stops .here (.inl (by simp only [Chart.form, Chart.turn, ha, hv]))
      | some v =>
        split at hc
        · rename_i hb
          obtain ⟨b, hb, ha'⟩ := Option.bind_eq_some_iff.mp hb
          have hv' := h.left (Facts.leftConst_eq hb) hv
          have ht : c.turn (.inside s.left vars) = .goes (yes.enter vars) := by simp [Chart.turn, ha, hv, hv', hN.answer ha']
          exact (ih hc (h.goLeft hN yes.moves) hw).before hL (.goes ht .here) (hL.refl m)
        · rename_i hb
          obtain ⟨b, hb, ha'⟩ := Option.bind_eq_some_iff.mp hb
          have hv' := h.left (Facts.leftConst_eq hb) hv
          have ht : c.turn (.inside s.left vars) = .goes (no.enter vars) := by simp [Chart.turn, ha, hv, hv', hN.answer ha']
          exact (ih hc (h.goLeft hN no.moves) hw).before hL (.goes ht .here) (hL.refl m)
        · cases hc
    · rename_i op args x xs after caught ha
      cases hv : vars.read args with
      | none => exact .stops .here (.inl (by simp only [Chart.form, Chart.turn, ha, hv]))
      | some vs =>
        have ht : c.turn (.inside s.left vars) = .runs op vs := by simp only [Chart.turn, ha, hv]
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨hh, hc⟩ := hc
        split at hc
        · rename_i b hb
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
          obtain ⟨rfl, hc⟩ := hc
          obtain ⟨k, g, hp, _, hs, hk⟩ := (hN.gives hb (h.fits hv) (w := u)).path o
          exact (ih hc (h.constLeft rfl) hw).before hL (alone_moves ha ht (hJ.gives hh hb (h.fits hv)) hp hs hk) (hL.refl m)
        · simp only [Bool.and_eq_true] at hc
          rcases hN.idle hc.1 hw with ⟨g, v, u', m', hp, hs, hk, hm, hw'⟩ | ⟨g, hp, hs⟩
          · obtain ⟨_, hn⟩ := hp.nexts
            exact (ih hc.2 ((h.forgetLeft fun z hz => finish_forgets hz).later hL hm) hw').before hL (alone_moves ha ht (hJ.idle hh hc.1 hn hs) hp hs hk) hm
          · exact .stops .here (.inr ⟨op, vs, g, ht, hp, hs⟩)
    · cases hc
  · -- right
    split at hc
    · rename_i e ha
      have ht : d.turn (.inside s.right vars') = .goes (e.enter vars') := by simp only [Chart.turn, ha]
      exact .goes ht .here (.inr less) (hL.refl m) hw (.inside hc (h.goRight hN e.moves))
    · rename_i ask y yes no ha
      split at hc
      · rename_i hb
        obtain ⟨b, hb, ha'⟩ := Option.bind_eq_some_iff.mp hb
        have ht : d.turn (.inside s.right vars') = .goes (yes.enter vars') := by simp [Chart.turn, ha, h.right (Facts.rightConst_eq hb), hN.answer ha']
        exact .goes ht .here (.inr less) (hL.refl m) hw (.inside hc (h.goRight hN yes.moves))
      · rename_i hb
        obtain ⟨b, hb, ha'⟩ := Option.bind_eq_some_iff.mp hb
        have ht : d.turn (.inside s.right vars') = .goes (no.enter vars') := by simp [Chart.turn, ha, h.right (Facts.rightConst_eq hb), hN.answer ha']
        exact .goes ht .here (.inr less) (hL.refl m) hw (.inside hc (h.goRight hN no.moves))
      · cases hc
    · rename_i op args y ys after caught ha
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hr', hc⟩ := hc
      split at hc
      · rename_i b hb
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨⟨hr, rfl⟩, hc⟩ := hc
        obtain ⟨ws, hws, hf⟩ := h.constants hr
        have ht : d.turn (.inside s.right vars') = .runs op ws := by simp only [Chart.turn, ha, hws]
        obtain ⟨k, g, _, hh, hs, _⟩ := (hN.gives hb hf (w := w)).path o'
        refine .alone ht (hJ.computes hr' hb hf) hh hs .here (.inr less) (hL.refl m) hw ?_
        rw [after_value ha]
        exact .inside hc (h.constRight rfl)
      · cases hc
    · cases hc
  · -- both
    have halt {t} (ht : c.turn (.inside s.left vars) = t) (hs : t = .stops) :
        Answers K (F := Chart.form M P) (G := Chart.form M Q) J c d (Reached c d role role' entries next fuel) (Waiting c d role role' entries next) m (rank fuel (n + 1) turned)
          (.inside s.left vars) u (.inside s.right vars') w o o' := .stops .here (.inl (ht.trans hs))
    have go {e : Chart.Edge P} {e' : Chart.Edge Q} (ht : c.turn (.inside s.left vars) = .goes (e.enter vars)) (ht' : d.turn (.inside s.right vars') = .goes (e'.enter vars'))
        (hc : check N.toKnows c d role role' entries next n true true (.follow N.undefined s.facts e e') = true) :
        Answers K (F := Chart.form M P) (G := Chart.form M Q) J c d (Reached c d role role' entries next fuel) (Waiting c d role role' entries next) m (rank fuel (n + 1) turned)
          (.inside s.left vars) u (.inside s.right vars') w o o' := .goes ht' (.goes ht .here) (.inl (by omega)) (hL.refl m) hw (.inside hc (h.follow hN e e'))
    split at hc
    · rename_i ha
      exact halt rfl (by simp only [Chart.turn, ha])
    · rename_i x y ha hb
      cases hv : x.get vars with
      | none => exact halt rfl (by simp only [Chart.turn, ha, hv])
      | some v =>
        obtain ⟨w', hw', hl⟩ := h.relatedSource hN hc hv
        exact .ends (d := .value v) (e := .value w') (by simp only [Chart.form, Chart.turn, hb, hw']) .here (by simp only [Chart.form, Chart.turn, ha, hv]) (hL.refl m) hw (.value hl)
    · rename_i x y ha hb
      cases hv : vars x with
      | none => exact halt rfl (by simp only [Chart.turn, ha, hv])
      | some v =>
        obtain ⟨w', hw', hl⟩ := h.related hN hc hv
        exact .ends (d := .thrown v) (e := .thrown w') (by simp only [Chart.form, Chart.turn, hb, hw']) .here (by simp only [Chart.form, Chart.turn, ha, hv]) (hL.refl m) hw (.thrown hl)
    · rename_i e e' ha hb
      exact go (by simp only [Chart.turn, ha]) (by simp only [Chart.turn, hb]) hc
    · rename_i ask x yes no ask' y yes' no' ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hr⟩, hy⟩, hn⟩ := hc
      cases hv : vars x with
      | none => exact halt rfl (by simp only [Chart.turn, ha, hv])
      | some v =>
        obtain ⟨w', hw', hl⟩ := h.related hN hr hv
        have same := hL.answer ask (.cons hl .nil)
        cases hq : M.answer ask [v] with
        | true => exact go (by simp [Chart.turn, ha, hv, hq]) (by simp [Chart.turn, hb, hw', ← same, hq]) hy
        | false => exact go (by simp [Chart.turn, ha, hv, hq]) (by simp [Chart.turn, hb, hw', ← same, hq]) hn
    · rename_i ask x arms otherwise ask' y arms' otherwise' ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨rfl, hr⟩, hl⟩, hz⟩, hd⟩ := hc
      cases hv : vars x with
      | none => exact halt rfl (by simp [Chart.turn, ha, hv])
      | some v =>
        obtain ⟨w', hw', hlw⟩ := h.related hN hr hv
        cases he : vars.pick ask v otherwise arms with
        | none => exact halt rfl (by simp [Chart.turn, ha, hv, he])
        | some e =>
          obtain ⟨e', he', hc⟩ := h.picking hL hN hlw (C := fun e e' => check N.toKnows c d role role' entries next n true true (.follow N.undefined s.facts e e') = true) hl
            (fun p hp => by simpa using List.all_eq_true.mp hz p hp) hd he
          exact go (by simp [Chart.turn, ha, hv, he]) (by simp [Chart.turn, hb, hw', he']) hc
    · rename_i op args x xs after caught op' args' y ys after' caught' ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨hr, hf⟩, hl⟩, hx⟩, hy⟩, hc⟩, hh⟩ := hc
      cases hv : vars.read args with
      | none => exact halt rfl (by simp only [Chart.turn, ha, hv])
      | some vs =>
        obtain ⟨ws, m', g, k, g', hws, hj, hm, hp, hn, hg⟩ := h.fitting hL hN hJ hr hf hv hw
        refine .runs (op := op) (vs := vs) (op' := op') (ws := ws) (calm := N.calm op) (by simp only [Chart.form, Chart.turn, hb, hws]) .here (by simp only [Chart.form, Chart.turn, ha, hv])
          hj hp hn hm hg (fun h => (hN.calm h vs u).path hp) (.inside ha hb (h.later hL hm) hl hx hy hc ?_)
        simp only [Bool.or_eq_true] at hh
        cases hh with
        | inl hh => exact .inl hh
        | inr hh =>
          split at hh
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨_, _, _, _, rfl, rfl, hh⟩)
          · cases hh
    · cases hc

/-- The check can't arrive anywhere before the second function has done something. So whatever it says of an entry is right. -/
theorem good_first (hL : L.Lawful) (hN : N.Lawful K) {J : Pairing (Chart.form M P) (Chart.form M Q)} (hJ : Enough L N role role' J) :
    ∀ {n : Nat} {turned : Bool} {s : State N.Const P Q}, check N.toKnows c d role role' entries next n turned false s = true → Good c d role role' entries next fuel K J n turned s
  | 0, _, _, hc => by rw [check] at hc; cases hc
  | _ + 1, _, _, hc => good_step hL hN hJ (good_first hL hN hJ) nofun hc

theorem good (hL : L.Lawful) (hN : N.Lawful K) {J : Pairing (Chart.form M P) (Chart.form M Q)} (hJ : Enough L N role role' J)
    (he : ∀ {i : Nat} {t}, entries[i]? = some t → check N.toKnows c d role role' entries next fuel false false t = true) :
    ∀ {n : Nat} {turned moved : Bool} {s : State N.Const P Q}, check N.toKnows c d role role' entries next n turned moved s = true → Good c d role role' entries next fuel K J n turned s
  | 0, _, _, _, hc => by rw [check] at hc; cases hc
  | _ + 1, _, _, _, hc => good_step hL hN hJ (good hL hN hJ he) (fun _ _ _ hi => good_first hL hN hJ (he hi)) hc

end

end Check

/-! ## The whole check -/

/-- What the search found: variables of the first function that have no value when it begins, and some of the second one; the entries, of which the first one is the beginning; who goes on at
each step; and after how many steps to give up. -/
structure Plan (C P Q : Type) where
  unset : List Nat
  unset' : List Nat
  entries : Array (Check.State C P Q)
  next : Bool → Bool → Check.State C P Q → Check.Step
  fuel : Nat

namespace Plan

/-- What is known when two functions begin: the parameters go together one by one, and nobody else has a value. -/
def first {C : Type} (un : C) (xs ys unset unset' : List Nat) : Check.Facts C :=
  ((({} : Check.Facts C).wrote xs ys).goLeft un (unset.map fun x => (x, .nothing))).goRight un (unset'.map fun y => (y, .nothing))

section
variable {Op Ask P Q : Type} (N : Knows Op Ask) (c : Chart Op Ask P) (d : Chart Op Ask Q) (plan : Plan N.Const P Q)

/-- Two functions do the same: the check goes through from the beginning and from every entry. Nothing is asked of the instructions when all of them are said to compute something. -/
def holds [DecidableEq P] [DecidableEq Q] [DecidableEq Op] [DecidableEq Ask] (role : P → Role := fun _ => .computes) (role' : Q → Role := fun _ => .computes) : Bool :=
  c.params.Nodup && d.params.Nodup && plan.unset.all (!c.params.contains ·) && plan.unset'.all (!d.params.contains ·) &&
    (match plan.entries[0]? with
      | some t => c.start.to = t.left && d.start.to = t.right && (Check.State.follow N.undefined (first N.undefined c.params d.params plan.unset plan.unset') c.start d.start).facts.implies t.facts
      | none => false) &&
    plan.entries.all (Check.check N c d role role' plan.entries plan.next plan.fuel false false)

end

variable {N : Known M} {P Q : Type}

open Check in
theorem first_holds {L : Likeness M} {mem : Memory M} {K : Recalls L mem} (hN : N.Lawful K) {m : L.Match} {xs ys unset unset' : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (hu : ∀ x ∈ unset, x ∉ xs) (hu' : ∀ y ∈ unset', y ∉ ys) {vs ws : List M.Value} (hp : Pairs (L.value m) vs ws) :
    Holds L N m (first N.undefined xs ys unset unset') (Vars.empty.setAll xs vs) (Vars.empty.setAll ys ws) := by
  have none {z : Nat} {k : Class N.Const} (h : ({} : Std.TreeMap Nat (Class N.Const))[z]? = some k) : False := by rw [Std.TreeMap.getElem?_emptyc] at h; cases h
  have hh : Holds L N m {} Vars.empty Vars.empty := ⟨fun h => (none h).elim, fun h => (none h).elim, fun h => (none h).elim, fun h => (none h).elim, fun h => (none h).elim, fun h => (none h).elim⟩
  have hh := ((hh.wrote (new := Vars.empty.setAll xs vs) (new' := Vars.empty.setAll ys ws) (fun _ h => setAll_other h) (fun _ h => setAll_other h)
    fun _ _ hz _ hv => setAll_zip hx hy hp hz hv).goLeft hN (unset.map fun x => (x, .nothing))).goRight hN (unset'.map fun y => (y, .nothing))
  have stays {us zs : List Nat} (hu : ∀ x ∈ us, x ∉ zs) (vs : List M.Value) : Chart.move (us.map fun x => (x, .nothing)) (Vars.empty.setAll zs vs) = Vars.empty.setAll zs vs := funext fun x => by
    simp only [Chart.move]
    split
    · rename_i s hs
      obtain ⟨z, hz, he⟩ := List.mem_map.mp (mem_of_lookup hs)
      cases he
      rw [setAll_other (hu _ hz)]
      rfl
    · rfl
  rw [stays hu, stays hu'] at hh
  exact hh

open Check in
/-- Two charts that pass the check do the same, and `J` holds of their instructions. -/
def simulates [DecidableEq P] [DecidableEq Q] [DecidableEq M.Op] [DecidableEq M.Ask] {L : Likeness M} {mem : Memory M} {K : Recalls L mem} (hL : L.Lawful) (hN : N.Lawful K)
    {c : Chart M.Op M.Ask P} {d : Chart M.Op M.Ask Q} {plan : Plan N.Const P Q} {role : P → Role} {role' : Q → Role} {J : Pairing (Chart.form M P) (Chart.form M Q)}
    (hJ : Enough L N role role' J) (h : plan.holds N.toKnows c d role role' = true) : Simulates K (F := Chart.form M P) (G := Chart.form M Q) J c d where
  At := Reached c d role role' plan.entries plan.next plan.fuel
  Waits := Waiting c d role role' plan.entries plan.next
  enter {m vs ws} hp := by
    simp only [holds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hu⟩, hu'⟩, h0⟩, he⟩ := h
    split at h0
    · rename_i t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      obtain ⟨⟨hl, hr⟩, hi⟩ := h0
      have hh := first_holds (m := m) hN hx hy hu hu' hp
      have hc := Array.all_eq_true_iff_forall_mem.mp he t (Array.mem_of_getElem? ht)
      exact ⟨_, .edge hc ((hh.follow hN c.start d.start).implies hN hi) (by rw [← hl]; rfl) (by rw [← hr]; rfl)⟩
    · cases h0
  after := by
    intro m calm p q a b hw hv hcalm
    cases hw with
    | @inside p q vars vars' F op args x xs after caught op' args' y ys after' caught' n hp hq hF hl hx hy hc hh =>
      cases hv with
      | @value v w hv =>
        rw [after_value hp, after_value hq]
        exact ⟨_, .inside hc (hF.finish hL hx hy hl hv)⟩
      | @thrown v w hv =>
        rcases hh with h | ⟨rfl, rfl⟩ | ⟨x, e, y, e', rfl, rfl, hc⟩
        · obtain ⟨_, h⟩ := hcalm h; cases h
        · refine ⟨0, ?_⟩
          simp only [Chart.form, Chart.after, hp, hq]
          exact .ends (.thrown hv)
        · simp only [Chart.form, Chart.after, hp, hq]
          exact ⟨_, .inside hc ((hF.bound x y hv).follow hN e e')⟩
  later := by
    intro m n calm p q hw hm
    cases hw with
    | inside hp hq hF hl hx hy hc hh => exact .inside hp hq (hF.later hL hm) hl hx hy hc hh
  swaps := by
    intro m n s t r p q hp hs
    cases hp with
    | inside hc h => exact .inside hc (h.swaps hN hs)
    | ends h =>
      cases h with
      | value h => exact .ends (.value (hs.value h))
      | thrown h => exact .ends (.thrown (hs.value h))
  swapsWaiting := by
    intro m n s t calm p q hw hs
    cases hw with
    | inside hp hq hF hl hx hy hc hh => exact .inside hp hq (hF.swaps hN hs) hl hx hy hc hh
  turn := by
    intro m r p q u w o o' hp hw
    cases hp with
    | inside hc h' =>
      refine good hL hN hJ (fun {i t} hi => ?_) hc h' hw
      simp only [holds, Bool.and_eq_true] at h
      exact Array.all_eq_true_iff_forall_mem.mp h.2 t (Array.mem_of_getElem? hi)
    | ends he => exact .ends rfl .here rfl (hL.refl m) hw he

end Plan

end ReactCompiler
