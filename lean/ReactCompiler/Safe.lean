import ReactCompiler.Core

/-!
# What safe means

A compiled component uses an object of an earlier render in the place of one that this render would have made. Everything else stays as it was (spec 001 FR2). So "safe" compares
what the output does with the runs of the source *in which objects may be reused*: at any time, objects that this call has made and that nobody else has seen can be replaced by
objects that an earlier call of the same function has made, when there is the same in them. None of these is changed from then on.

"Exact" compares with the runs of the source as they are (spec 001 FR3).
-/

namespace ReactCompiler

/-! ## What runs, and what one sees of it -/

/-- Something that runs. More than one thing can come next. -/
structure Runs (M : Meaning) where
  State : Type
  /-- Whoever uses the functions is an instruction on its way. -/
  start : M.Going → State
  next : State → State → Prop
  /-- It waits for something from outside. The instruction says what can come (`Meaning.step`). -/
  waits : State → M.Going → Prop
  /-- It waited, this came, and it goes on. -/
  gets : State → M.Choice → State → Prop
  ends : State → End M.Value → M.World → Prop
  /-- Nothing is known of what comes here, and nothing is claimed. -/
  stops : State → Prop

namespace Runs

variable {M : Meaning} (R : Runs M)

/-- A run from one state to another: what it waited for on the way, and what came. -/
inductive To : R.State → List (M.Going × M.Choice) → R.State → Prop where
  | here {s} : To s [] s
  | next {s s' t u} (h : R.next s s') (hr : To s' t u) : To s t u
  | gets {s g x s' t u} (hw : R.waits s g) (h : R.gets s x s') (hr : To s' t u) : To s ((g, x) :: t) u

/-- What one sees of a run that is here. -/
inductive Shows : R.State → Seen M → Prop where
  | waits {s g} (h : R.waits s g) : Shows s (.waits g)
  | ended {s e w} (h : R.ends s e w) : Shows s (.ended e w)

/-- From here it can go on for ever, and waits for nothing. -/
def Forever (s : R.State) : Prop := ∃ f : Nat → R.State, f 0 = s ∧ ∀ n, R.next (f n) (f (n + 1))

end Runs

section
variable {M : Meaning}

/-- Two runs waited for the same things, as far as anybody can tell, and the same came. -/
abbrev Heard (L : Likeness M) : List (M.Going × M.Choice) → List (M.Going × M.Choice) → Prop :=
  Pairs fun a b => (∃ m, L.going m a.1 b.1) ∧ a.2 = b.2

/-- With what was heard, or with the first part of it, the run can come to a point where nothing is known. -/
def Runs.Unknown (L : Likeness M) (R : Runs M) (g : M.Going) (t : List (M.Going × M.Choice)) : Prop :=
  ∃ t₁ t₂ t' s, t = t₁ ++ t₂ ∧ Heard L t' t₁ ∧ R.To (R.start g) t' s ∧ R.stops s

/-- Whatever the second one does, the first one can do, as far as anybody sees. Whoever uses the functions is the same, and the same comes from outside. Where nothing is known
of the first one, nothing is claimed. -/
structure Covers (L : Likeness M) (A B : Runs M) : Prop where
  shows : ∀ {g t b s}, B.To (B.start g) t b → B.Shows b s →
    (∃ t' a m s', Heard L t' t ∧ A.To (A.start g) t' a ∧ A.Shows a s' ∧ L.Sees m s' s) ∨ A.Unknown L g t
  forever : ∀ {g t b}, B.To (B.start g) t b → B.Forever b → (∃ t' a, Heard L t' t ∧ A.To (A.start g) t' a ∧ A.Forever a) ∨ A.Unknown L g t
  stops : ∀ {g t b}, B.To (B.start g) t b → B.stops b → A.Unknown L g t
  /-- The second one doesn't just stand still. -/
  goes : ∀ {g t b}, B.To (B.start g) t b → (∃ b', B.next b b') ∨ (∃ s, B.Shows b s) ∨ B.stops b

end

section
variable {M : Meaning}

/-! ## Lists that go together -/

theorem Pairs.append {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} {as' : List α} {bs' : List β} (h : Pairs R as bs) (h' : Pairs R as' bs') :
    Pairs R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem Pairs.trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T a c) {as : List α} {bs : List β} {cs : List γ}
    (h₁ : Pairs R as bs) (h₂ : Pairs S bs cs) : Pairs T as cs := by
  induction h₁ generalizing cs with
  | nil => cases h₂; exact .nil
  | cons ha _ ih => cases h₂ with | cons hb hs => exact .cons (h _ _ _ ha hb) (ih hs)

/-- Where the second list ends in two parts, the first one does. -/
theorem Pairs.split {α β : Type} {R : α → β → Prop} : ∀ {as : List α} (bs bs' : List β), Pairs R as (bs ++ bs') → ∃ as₁ as₂, as = as₁ ++ as₂ ∧ Pairs R as₁ bs ∧ Pairs R as₂ bs'
  | _, [], _, h => ⟨[], _, rfl, .nil, h⟩
  | _, b :: bs, bs', .cons ha hs => by
    obtain ⟨as₁, as₂, rfl, h₁, h₂⟩ := Pairs.split bs bs' hs
    exact ⟨_ :: as₁, as₂, rfl, .cons ha h₁, h₂⟩

theorem Runs.To.trans {R : Runs M} {s u v : R.State} {t t' : List (M.Going × M.Choice)} (h : R.To s t u) (h' : R.To u t' v) : R.To s (t ++ t') v := by
  induction h with
  | here => exact h'
  | next h _ ih => exact .next h (ih h')
  | gets hw h _ ih => exact .gets hw h (ih h')

theorem Heard.refl {L : Likeness M} (hL : L.Lawful) (t : List (M.Going × M.Choice)) : Heard L t t := Pairs.refl (fun a => ⟨hL.self a.1, rfl⟩) t

theorem Heard.trans {L : Likeness M} (hL : L.Lawful) {t u v : List (M.Going × M.Choice)} (h : Heard L t u) (h' : Heard L u v) : Heard L t v :=
  Pairs.trans (fun a b c h h' => by
    obtain ⟨⟨m, hm⟩, e⟩ := h
    obtain ⟨⟨n, hn⟩, e'⟩ := h'
    obtain ⟨o, ho⟩ := hL.comp (.waits hm) (.waits hn)
    cases ho with | waits ho => exact ⟨⟨o, ho⟩, e.trans e'⟩) h h'

theorem Runs.Unknown.heard {L : Likeness M} (hL : L.Lawful) {R : Runs M} {g : M.Going} {t t' : List (M.Going × M.Choice)} (h : R.Unknown L g t') (ht : Heard L t' t) :
    R.Unknown L g t := by
  obtain ⟨t₁, t₂, u, s, rfl, hu, hr, hs⟩ := h
  have : ∃ v₁ v₂, t = v₁ ++ v₂ ∧ Pairs (fun a b : M.Going × M.Choice => (∃ m, L.going m a.1 b.1) ∧ a.2 = b.2) t₁ v₁ := by
    clear hu
    induction t₁ generalizing t with
    | nil => exact ⟨[], t, rfl, .nil⟩
    | cons a t₁ ih =>
      cases ht with
      | cons ha ht =>
        obtain ⟨v₁, v₂, rfl, hv⟩ := ih ht
        exact ⟨_ :: v₁, v₂, rfl, .cons ha hv⟩
  obtain ⟨v₁, v₂, rfl, hv⟩ := this
  exact ⟨v₁, v₂, u, s, rfl, Heard.trans hL hu hv, hr, hs⟩

theorem Runs.Unknown.more {L : Likeness M} {R : Runs M} {g : M.Going} {t : List (M.Going × M.Choice)} (h : R.Unknown L g t) (u : List (M.Going × M.Choice)) :
    R.Unknown L g (t ++ u) := by
  obtain ⟨t₁, t₂, t', s, rfl, hu, hr, hs⟩ := h
  exact ⟨t₁, t₂ ++ u, t', s, List.append_assoc .., hu, hr, hs⟩

/-- What covers something that covers a third one covers that, too. -/
theorem Covers.trans {L : Likeness M} (hL : L.Lawful) {A B C : Runs M} (h : Covers L A B) (h' : Covers L B C) : Covers L A C := by
  have unknown {g t} (hu : B.Unknown L g t) : A.Unknown L g t := by
    obtain ⟨t₁, t₂, t', s, rfl, ht, hr, hs⟩ := hu
    exact ((h.stops hr hs).heard hL ht).more t₂
  refine ⟨fun hr hs => ?_, fun hr hf => ?_, fun hr hs => unknown (h'.stops hr hs), h'.goes⟩
  · rcases h'.shows hr hs with ⟨t', b, m, s', ht, hb, hs', hm⟩ | hu
    · rcases h.shows hb hs' with ⟨t'', a, n, s'', ht', ha, hs'', hn⟩ | hu
      · obtain ⟨o, ho⟩ := hL.comp hn hm
        exact .inl ⟨t'', a, o, s'', Heard.trans hL ht' ht, ha, hs'', ho⟩
      · exact .inr (hu.heard hL ht)
    · exact .inr (unknown hu)
  · rcases h'.forever hr hf with ⟨t', b, ht, hb, hf'⟩ | hu
    · rcases h.forever hb hf' with ⟨t'', a, ht', ha, hf''⟩ | hu
      · exact .inl ⟨t'', a, Heard.trans hL ht' ht, ha, hf''⟩
      · exact .inr (hu.heard hL ht)
    · exact .inr (unknown hu)

end

/-! ## The runs of a program -/

section
variable {M : Meaning} {F : Form M}

/-- The runs of a program as it is written. -/
def plain (P : Program F) : Runs M where
  State := Conf F
  start g := ⟨.instr g, []⟩
  next c c' := step P c = .next c'
  waits c g := ∃ k, step P c = .needs g k
  gets c x c' := ∃ g k, step P c = .needs g k ∧ k x = some c'
  ends c e w := step P c = .ended e w
  stops c := step P c = .stopped

end

/-! ## Objects -/

/-- The objects of a program: where each of them is, and what is in it. The last five say what comes of something when other objects take the place of those in it. -/
structure Memory (M : Meaning) where
  /-- Where an object is. -/
  Ref : Type
  /-- What is in an object. -/
  Cell : Type
  /-- The world without its objects: who is running, and what the host keeps. -/
  Rest : Type
  /-- What is in the object that is there; `none` as long as there is none. -/
  cell : M.World → Ref → Option Cell
  rest : M.World → Rest
  /-- The world that an instruction on its way has with it. -/
  world : M.Going → M.World
  onValue : (Ref → Ref) → M.Value → M.Value
  onCell : (Ref → Ref) → Cell → Cell
  onRest : (Ref → Ref) → Rest → Rest
  /-- Of an instruction that waits for a function that it called. -/
  onWaiting : (Ref → Ref) → M.Going → M.Going

section
variable {M : Meaning} {F : Form M} (mem : Memory M)

def Layer.on (s : mem.Ref → mem.Ref) : Layer F → Layer F
  | .function f p => .function f (F.map (mem.onValue s) p)
  | .instr g => .instr (mem.onWaiting s g)

def Conf.world (c : Conf F) : M.World :=
  match c.now with
  | .function _ _ w => w
  | .instr g => mem.world g

/-! ## Runs with reuse -/

/-- A call that is running. -/
structure Call where
  /-- The world that it began in. -/
  began : M.World
  /-- The objects of earlier calls that stand for some of its own. -/
  reused : mem.Ref → Prop

/-- What a run with reuse remembers. -/
structure Past where
  /-- The calls that are running, the innermost first. -/
  calls : List (Call mem)
  /-- The objects that the calls of a function have made, when they have ended. -/
  made : M.Fn → mem.Ref → Prop
  /-- The objects that stand for others. Nobody changes them from then on. -/
  kept : mem.Ref → Prop

/-- Nothing has happened yet. -/
def Past.none : Past mem := ⟨[], fun _ _ => False, fun _ => False⟩

variable {mem}

/-- What is remembered after the step that comes next: a call begins, or ends. -/
def Past.after (P : Program F) (o : Past mem) : Conf F → Past mem
  | ⟨.instr g, _⟩ => match M.step g with
    | .calls _ _ w => { o with calls := ⟨w, fun _ => False⟩ :: o.calls }
    | _ => o
  | ⟨.function f p w, _⟩ => match F.turn (P f) p, o.calls with
    | .ends _, c :: calls => { o with calls, made := fun h r => o.made h r ∨ h = f ∧ mem.cell c.began r = .none ∧ mem.cell w r ≠ .none }
    | _, _ => o

/-- The objects that `s` replaces (those that it doesn't leave as they are) and those that it puts in their place, in a call `c` of `f` that is the innermost one. -/
structure Past.Replaces (o : Past mem) (s : mem.Ref → mem.Ref) (c : Call mem) (f : M.Fn) (w : M.World) (below : List (Layer F)) : Prop where
  /-- This call has made what is replaced. -/
  new : ∀ r, s r ≠ r → mem.cell c.began r = .none ∧ mem.cell w r ≠ .none
  /-- An earlier call of the same function has made what comes in its place. -/
  old : ∀ r, s r ≠ r → o.made f (s r)
  /-- In both is the same. -/
  same : ∀ r, s r ≠ r → mem.cell w (s r) = (mem.cell w r).map (mem.onCell s)
  /-- Two objects stay two. -/
  two : ∀ r t, s r ≠ r → s t ≠ t → s r = s t → r = t
  once : ∀ r, s r ≠ r → ¬c.reused (s r)
  /-- Nobody else has seen what is replaced: it is in no other object, -/
  objects : ∀ r x, s r = r → mem.cell w r = some x → mem.onCell s x = x
  /-- nothing else in the world has it, -/
  rest : mem.onRest s (mem.rest w) = mem.rest w
  /-- and nobody who waits for this call. -/
  below : ∀ l ∈ below, l.on mem s = l

/-- Objects are replaced, or none. They are only in the variables of the function that is running, so nothing else changes. -/
inductive Past.Reuses : Conf F × Past mem → Conf F × Past mem → Prop where
  | nothing {c} : Past.Reuses c c
  | objects {f p w below o c calls s} (hc : o.calls = c :: calls) (h : o.Replaces s c f w below) :
      Past.Reuses (⟨.function f p w, below⟩, o) (⟨.function f (F.map (mem.onValue s) p) w, below⟩,
        { o with
          calls := { c with reused := fun t => c.reused t ∨ ∃ r, s r ≠ r ∧ s r = t } :: calls
          kept := fun t => o.kept t ∨ ∃ r, s r ≠ r ∧ s r = t })

/-- What stands for something else is not changed. -/
def Past.Leaves (o : Past mem) (c c' : Conf F) : Prop := ∀ r, o.kept r → mem.cell (c'.world mem) r = mem.cell (c.world mem) r

variable (mem)

/-- spec 001 FR2: the runs of a program in which objects may be reused. -/
def reusing (P : Program F) : Runs M where
  State := Conf F × Past mem
  start g := (⟨.instr g, []⟩, .none mem)
  next c c' := ∃ d, Past.Reuses c d ∧ step P d.1 = .next c'.1 ∧ d.2.Leaves d.1 c'.1 ∧ c'.2 = d.2.after P d.1
  waits c g := ∃ k, step P c.1 = .needs g k
  gets c x c' := ∃ g k, step P c.1 = .needs g k ∧ k x = some c'.1 ∧ c.2.Leaves c.1 c'.1 ∧ c'.2 = c.2
  ends c e w := step P c.1 = .ended e w
  stops c := step P c.1 = .stopped

/-! ## Safe and exact -/

variable (L : Likeness M)

/-- spec 001 FR2: whoever uses the functions, and whatever comes from outside, what `out` does is what the program can do when objects may be reused. -/
def Safe (P : Program F) (out : Runs M) : Prop := Covers L (reusing mem P) out

/-- spec 001 FR3: what `out` does is what the program does. -/
def Exact (P : Program F) (out : Runs M) : Prop := Covers L (plain P) out

end

section
variable {M : Meaning} {F : Form M} {mem : Memory M}

/-- A run of the program as it is written is one in which nothing is reused. -/
theorem To.nothing {P : Program F} {c d : (plain P).State} {t : List (M.Going × M.Choice)} (h : (plain P).To c t d) :
    ∀ o : Past mem, (∀ r, ¬o.kept r) → ∃ o' : Past mem, (∀ r, ¬o'.kept r) ∧ (reusing mem P).To (c, o) t (d, o') := by
  have kept (o : Past mem) (c : Conf F) (ho : ∀ r, ¬o.kept r) : ∀ r, ¬(o.after P c).kept r := by
    unfold Past.after
    split <;> split <;> exact ho
  induction h with
  | here => exact fun o ho => ⟨o, ho, .here⟩
  | @next s s' t u h _ ih =>
    intro o ho
    obtain ⟨o', ho', hr⟩ := ih (o.after P s) (kept o s ho)
    exact ⟨o', ho', .next (R := reusing mem P) (s' := (s', o.after P s)) ⟨(s, o), .nothing, h, fun r hr => absurd hr (ho r), rfl⟩ hr⟩
  | @gets s g x s' t u hw h _ ih =>
    intro o ho
    obtain ⟨o', ho', hr⟩ := ih o ho
    obtain ⟨g', k, hk, hx⟩ := h
    exact ⟨o', ho', .gets (R := reusing mem P) (s' := (s', o)) hw ⟨g', k, hk, hx, fun r hr => absurd hr (ho r), rfl⟩ hr⟩

theorem plain_goes (P : Program F) (c : Conf F) : (∃ c', (plain P).next c c') ∨ (∃ s, (plain P).Shows c s) ∨ (plain P).stops c := by
  cases h : step P c with
  | next c' => exact .inl ⟨c', h⟩
  | needs g k => exact .inr (.inl ⟨_, .waits ⟨k, h⟩⟩)
  | ended e w => exact .inr (.inl ⟨_, .ended h⟩)
  | stopped => exact .inr (.inr h)

theorem reusing_plain {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) (P : Program F) : Covers L (reusing mem P) (plain P) := by
  have start {g t b} (h : (plain P).To ((plain P).start g) t b) := To.nothing (mem := mem) h (.none mem) fun _ h => h
  refine ⟨fun h hs => .inl ?_, fun h hf => .inl ?_, fun h hs => ?_, fun _ => plain_goes P _⟩
  · rename_i g t b s
    obtain ⟨o, _, hr⟩ := start h
    cases hs with
    | waits hw => obtain ⟨m, hm⟩ := hL.self _; exact ⟨t, _, m, _, .refl hL t, hr, .waits (R := reusing mem P) hw, .waits hm⟩
    | ended he => obtain ⟨m, hm⟩ := hv _ _; exact ⟨t, _, m, _, .refl hL t, hr, .ended (R := reusing mem P) he, hm⟩
  · rename_i g t b
    obtain ⟨o, ho, hr⟩ := start h
    obtain ⟨f, rfl, hf⟩ := hf
    have kept (o : Past mem) (c : Conf F) (ho : ∀ r, ¬o.kept r) : ∀ r, ¬(o.after P c).kept r := by
      unfold Past.after
      split <;> split <;> exact ho
    let past : Nat → Past mem := fun n => n.rec o fun n o => o.after P (f n)
    have hp : ∀ n r, ¬(past n).kept r := fun n => by
      induction n with
      | zero => exact ho
      | succ n ih => exact kept _ _ ih
    exact ⟨t, _, .refl hL t, hr, fun n => (f n, past n), rfl, fun n => ⟨(f n, past n), .nothing, hf n, fun r hr => absurd hr (hp n r), rfl⟩⟩
  · rename_i g t b
    obtain ⟨o, _, hr⟩ := start h
    exact ⟨t, [], t, _, (List.append_nil t).symm, .refl hL t, hr, hs⟩

/-- What is exact is safe. -/
theorem Exact.safe {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) {P : Program F} {out : Runs M} (h : Exact L P out) :
    Safe mem L P out := (reusing_plain hL hv P).trans hL h

end

end ReactCompiler
