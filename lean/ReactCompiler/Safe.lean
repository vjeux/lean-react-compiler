import ReactCompiler.Core

/-!
# What safe means

A compiled component uses an object of an earlier render in the place of one that this render would have made. Everything else stays as it was (spec 001 FR2). So "safe" compares
what the output does with the runs of the source *in which objects may be reused*: at any time, objects that this call has made and that nobody else has seen can be replaced by
objects that an earlier call of the same function has made, when there is the same in them. None of these is changed from then on.

"Exact" compares with the runs of the source as they are (spec 001 FR3).

Both are about one user of the functions, `g`: whoever calls them, in whatever order. A rule of React is a statement about what this user and the functions do together
(`ReactCompiler.Rules`), so a theorem says for which users the output is safe.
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

/-- It never just stands still. -/
def Moves : Prop := ∀ s, (∃ t, R.next s t) ∨ (∃ x, R.Shows s x) ∨ R.stops s

end Runs

section
variable {M : Meaning}

/-- Two runs waited for the same things, as far as anybody can tell, and the same came. -/
abbrev Heard (L : Likeness M) : List (M.Going × M.Choice) → List (M.Going × M.Choice) → Prop :=
  Pairs fun a b => (∃ m, L.asks m a.1 b.1) ∧ a.2 = b.2

/-- With what was heard, or with the first part of it, the run can come to a point where nothing is known. -/
def Runs.Unknown (L : Likeness M) (g : M.Going) (R : Runs M) (t : List (M.Going × M.Choice)) : Prop :=
  ∃ t₁ t₂ t' s, t = t₁ ++ t₂ ∧ Heard L t' t₁ ∧ R.To (R.start g) t' s ∧ R.stops s

/-- Whatever the second one does, the first one can do, as far as anybody sees. `g` uses both, and the same comes from outside. Where nothing is known of the first one, nothing
is claimed. -/
structure Covers (L : Likeness M) (g : M.Going) (A B : Runs M) : Prop where
  shows : ∀ {t b s}, B.To (B.start g) t b → B.Shows b s →
    (∃ t' a m s', Heard L t' t ∧ A.To (A.start g) t' a ∧ A.Shows a s' ∧ L.Sees m s' s) ∨ A.Unknown L g t
  forever : ∀ {t b}, B.To (B.start g) t b → B.Forever b → (∃ t' a, Heard L t' t ∧ A.To (A.start g) t' a ∧ A.Forever a) ∨ A.Unknown L g t
  stops : ∀ {t b}, B.To (B.start g) t b → B.stops b → A.Unknown L g t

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

theorem Runs.To.trans {R : Runs M} {s u v : R.State} {t t' : List (M.Going × M.Choice)} (h : R.To s t u) (h' : R.To u t' v) : R.To s (t ++ t') v := by
  induction h with
  | here => exact h'
  | next h _ ih => exact .next h (ih h')
  | gets hw h _ ih => exact .gets hw h (ih h')

theorem Heard.refl {L : Likeness M} (hL : L.Lawful) (t : List (M.Going × M.Choice)) : Heard L t t := Pairs.refl (fun a => ⟨(hL.self a.1).imp fun _ h => hL.going_asks h, rfl⟩) t

theorem Heard.trans {L : Likeness M} (hL : L.Lawful) {t u v : List (M.Going × M.Choice)} (h : Heard L t u) (h' : Heard L u v) : Heard L t v :=
  Pairs.trans (fun a b c h h' => by
    obtain ⟨⟨m, hm⟩, e⟩ := h
    obtain ⟨⟨n, hn⟩, e'⟩ := h'
    obtain ⟨o, ho⟩ := hL.comp (.waits hm) (.waits hn)
    cases ho with | waits ho => exact ⟨⟨o, ho⟩, e.trans e'⟩) h h'

theorem Runs.Unknown.heard {L : Likeness M} (hL : L.Lawful) {R : Runs M} {g : M.Going} {t t' : List (M.Going × M.Choice)} (h : R.Unknown L g t') (ht : Heard L t' t) :
    R.Unknown L g t := by
  obtain ⟨t₁, t₂, u, s, rfl, hu, hr, hs⟩ := h
  have : ∃ v₁ v₂, t = v₁ ++ v₂ ∧ Heard L t₁ v₁ := by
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
theorem Covers.trans {L : Likeness M} (hL : L.Lawful) {g : M.Going} {A B C : Runs M} (h : Covers L g A B) (h' : Covers L g B C) : Covers L g A C := by
  have unknown {t} (hu : B.Unknown L g t) : A.Unknown L g t := by
    obtain ⟨t₁, t₂, t', s, rfl, ht, hr, hs⟩ := hu
    exact ((h.stops hr hs).heard hL ht).more t₂
  refine ⟨fun hr hs => ?_, fun hr hf => ?_, fun hr hs => unknown (h'.stops hr hs)⟩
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

/-- What covers something up to equality covers it up to any likeness. -/
theorem Covers.of_equal {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) {g : M.Going} {A B : Runs M} (h : Covers (.equal M) g A B) :
    Covers L g A B := by
  have heard {t u} (h : Heard (.equal M) t u) : Heard L t u := by
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨⟨_, hm⟩, e⟩ := h
      exact .cons ⟨by rw [show _ = _ from hm]; exact (hL.self _).imp fun _ h => hL.going_asks h, e⟩ ih
  have unknown {t} (h : A.Unknown (.equal M) g t) : A.Unknown L g t := by
    obtain ⟨t₁, t₂, t', s, ht, hu, hr, hs⟩ := h
    exact ⟨t₁, t₂, t', s, ht, heard hu, hr, hs⟩
  refine ⟨fun hr hs => ?_, fun hr hf => ?_, fun hr hs => unknown (h.stops hr hs)⟩
  · rcases h.shows hr hs with ⟨t', a, m, s', ht, ha, hs', hm⟩ | hu
    · cases hm with
      | waits hg =>
        cases hg
        obtain ⟨n, hn⟩ := hL.self _
        exact .inl ⟨t', a, n, _, heard ht, ha, hs', .waits (hL.going_asks hn)⟩
      | ended he hw =>
        cases he.eq; cases hw
        obtain ⟨n, hn⟩ := hv _ _
        exact .inl ⟨t', a, n, _, heard ht, ha, hs', hn⟩
    · exact .inr (unknown hu)
  · rcases h.forever hr hf with ⟨t', a, ht, ha, hf'⟩ | hu
    · exact .inl ⟨t', a, heard ht, ha, hf'⟩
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

theorem plain_moves (P : Program F) : (plain P).Moves := fun c => by
  cases h : step P c with
  | next c' => exact .inl ⟨c', h⟩
  | needs g k => exact .inr (.inl ⟨_, .waits ⟨k, h⟩⟩)
  | ended e w => exact .inr (.inl ⟨_, .ended h⟩)
  | stopped => exact .inr (.inr h)

end

/-! ## Objects -/

/-- The objects of a program: where each of them is, and what is in it. The last four say what comes of something when other objects take the place of those in it. -/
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

/-- The objects that `s` replaces (those that it doesn't leave as they are) and those that it puts in their place, in a call `c` of `f` that is the innermost one. `w'` is the world
after it. -/
structure Past.Replaces (o : Past mem) (s : mem.Ref → mem.Ref) (c : Call mem) (f : M.Fn) (w w' : M.World) : Prop where
  /-- This call has made what is replaced. -/
  new : ∀ r, s r ≠ r → mem.cell c.began r = .none ∧ mem.cell w r ≠ .none
  /-- An earlier call of the same function has made what comes in its place. -/
  old : ∀ r, s r ≠ r → o.made f (s r)
  /-- In both is the same. -/
  same : ∀ r, s r ≠ r → mem.cell w (s r) = (mem.cell w r).map (mem.onCell s)
  /-- Two objects stay two. -/
  two : ∀ r t, s r ≠ r → s t ≠ t → s r = s t → r = t
  once : ∀ r, s r ≠ r → ¬c.reused (s r)
  /-- Nobody else has seen what is replaced: it is in no object that was there before this call, -/
  objects : ∀ r x, mem.cell c.began r ≠ .none → mem.cell w r = some x → mem.onCell s x = x
  /-- and nothing else in the world has it. -/
  rest : mem.onRest s (mem.rest w) = mem.rest w
  /-- It is replaced in all other objects of this call, -/
  others : ∀ r, s r = r → mem.cell w' r = (mem.cell w r).map (mem.onCell s)
  /-- and nothing else happens. -/
  replaced : ∀ r, s r ≠ r → mem.cell w' r = mem.cell w r
  still : mem.rest w' = mem.rest w

/-- What is remembered when `s` has replaced some objects. -/
def Past.with (o : Past mem) (s : mem.Ref → mem.Ref) (c : Call mem) (calls : List (Call mem)) : Past mem where
  calls := { c with reused := fun t => c.reused t ∨ ∃ r, s r ≠ r ∧ s r = t } :: calls
  made := o.made
  kept t := o.kept t ∨ ∃ r, s r ≠ r ∧ s r = t

/-- Objects are replaced, as often as one likes. -/
inductive Past.Reuses : Conf F × Past mem → Conf F × Past mem → Prop where
  | nothing {c} : Past.Reuses c c
  | objects {f p w w' below o c calls s d} (hc : o.calls = c :: calls) (h : o.Replaces s c f w w')
      (hr : Past.Reuses (⟨.function f (F.map (mem.onValue s) p) w', below.map (·.on mem s)⟩, o.with s c calls) d) : Past.Reuses (⟨.function f p w, below⟩, o) d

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
  ends c e w := ∃ d, Past.Reuses c d ∧ step P d.1 = .ended e w
  stops c := ∃ d, Past.Reuses c d ∧ step P d.1 = .stopped

/-! ## Safe and exact -/

variable (L : Likeness M) (g : M.Going)

/-- spec 001 FR2: with `g` as their user, and whatever comes from outside, what `out` does is what the functions of the program can do when objects may be reused.

It wouldn't do to say that `out` is covered by *some* program that nobody can tell from this one. That one can notice that an object was reused, and do anything then:
`a = {}; if (a === old) erase()`, where `old` is from an earlier render. As it is written, `a` is always another object, so nobody can tell it from a program without `erase`. So a
pass has to keep the runs with reuse, too, and not only the others (`Safe.before`). -/
def Safe (P : Program F) (out : Runs M) : Prop := Covers L g (reusing mem P) out ∧ out.Moves

/-- spec 001 FR3: what `out` does is what the program does. -/
def Exact (P : Program F) (out : Runs M) : Prop := Covers L g (plain P) out ∧ out.Moves

end

section
variable {M : Meaning} {F : Form M} {mem : Memory M}

theorem Past.kept_after (P : Program F) (o : Past mem) (c : Conf F) : (o.after P c).kept = o.kept := by
  unfold Past.after
  split <;> split <;> rfl

/-- A run of the program as it is written is one in which nothing is reused. -/
theorem To.nothing {P : Program F} {c d : (plain P).State} {t : List (M.Going × M.Choice)} (h : (plain P).To c t d) :
    ∀ o : Past mem, (∀ r, ¬o.kept r) → ∃ o' : Past mem, (∀ r, ¬o'.kept r) ∧ (reusing mem P).To (c, o) t (d, o') := by
  induction h with
  | here => exact fun o ho => ⟨o, ho, .here⟩
  | @next s s' t u h _ ih =>
    intro o ho
    obtain ⟨o', ho', hr⟩ := ih (o.after P s) (fun r => by rw [Past.kept_after P o s]; exact ho r)
    exact ⟨o', ho', .next (R := reusing mem P) (s' := (s', o.after P s)) ⟨(s, o), .nothing, h, fun r hr => absurd hr (ho r), rfl⟩ hr⟩
  | @gets s g x s' t u hw h _ ih =>
    intro o ho
    obtain ⟨o', ho', hr⟩ := ih o ho
    obtain ⟨g', k, hk, hx⟩ := h
    exact ⟨o', ho', .gets (R := reusing mem P) (s' := (s', o)) hw ⟨g', k, hk, hx, fun r hr => absurd hr (ho r), rfl⟩ hr⟩

theorem reusing_plain {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) {g : M.Going} (P : Program F) :
    Covers L g (reusing mem P) (plain P) := by
  have start {t b} (h : (plain P).To ((plain P).start g) t b) := To.nothing (mem := mem) h (.none mem) fun _ h => h
  refine ⟨fun h hs => .inl ?_, fun h hf => .inl ?_, fun h hs => ?_⟩
  · rename_i t b s
    obtain ⟨o, _, hr⟩ := start h
    cases hs with
    | waits hw => obtain ⟨m, hm⟩ := hL.self _; exact ⟨t, _, m, _, .refl hL t, hr, .waits (R := reusing mem P) hw, .waits (hL.going_asks hm)⟩
    | ended he => obtain ⟨m, hm⟩ := hv _ _; exact ⟨t, _, m, _, .refl hL t, hr, .ended (R := reusing mem P) ⟨_, .nothing, he⟩, hm⟩
  · rename_i t b
    obtain ⟨o, ho, hr⟩ := start h
    obtain ⟨f, rfl, hf⟩ := hf
    let past : Nat → Past mem := fun n => n.rec o fun n o => o.after P (f n)
    have hp : ∀ n r, ¬(past n).kept r := fun n => by
      induction n with
      | zero => exact ho
      | succ n ih => exact fun r h => ih r (congrFun (Past.kept_after P (past n) (f n)) r ▸ h)
    exact ⟨t, _, .refl hL t, hr, fun n => (f n, past n), rfl, fun n => ⟨(f n, past n), .nothing, hf n, fun r hr => absurd hr (hp n r), rfl⟩⟩
  · rename_i t b
    obtain ⟨o, _, hr⟩ := start h
    exact ⟨t, [], t, _, (List.append_nil t).symm, .refl hL t, hr, _, .nothing, hs⟩

/-- What is exact is safe. -/
theorem Exact.safe {L : Likeness M} (hL : L.Lawful) (hv : ∀ e w, ∃ m, L.Sees m (.ended e w) (.ended e w)) {g : M.Going} {P : Program F} {out : Runs M} (h : Exact L g P out) :
    Safe mem L g P out := ⟨(reusing_plain hL hv P).trans hL h.1, h.2⟩

/-- Passes come before the blocks are remembered, and after it. -/
theorem Safe.before {L : Likeness M} (hL : L.Lawful) {g : M.Going} {G : Form M} {P : Program F} {Q : Program G} {out : Runs M} (h : Covers L g (reusing mem P) (reusing mem Q))
    (h' : Safe mem L g Q out) : Safe mem L g P out := ⟨h.trans hL h'.1, h'.2⟩

theorem Safe.after {L : Likeness M} (hL : L.Lawful) {g : M.Going} {P : Program F} {out out' : Runs M} (h : Safe mem L g P out) (h' : Covers L g out out') (hm : out'.Moves) :
    Safe mem L g P out' := ⟨h.1.trans hL h', hm⟩

end

end ReactCompiler
