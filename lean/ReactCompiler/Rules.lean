import ReactCompiler.Blocks.Laws

/-!
# The Rules of React

What the output relies on and the compiler can't see in the function: what the functions do that it calls, and what becomes of objects when a render has ended. Each rule is a statement
about the runs of the program, with the sentence of React's documentation that it comes from (https://react.dev/reference/rules). A program that has all of them for its user `g` keeps
them (`Rules.Kept`), and a theorem about the output says that it relies on that.

They are about the runs in which objects may be reused (`reusing`), since these are what the output does. A program can find out that an object was reused, and break a rule only then.

A **render** is a call of a component or a hook: of a function for which `render` holds. What an instruction is for React is told by its `Role`.
-/

namespace ReactCompiler.Rules

/-- What an instruction is. The compiler reads that off the source: `useState` is a hook since its name begins with *use*. -/
inductive Role where
  /-- It looks at something: `a.b`, a variable of the module. -/
  | reads
  /-- It computes something that is no object: `a + b`, `typeof a`, `1`. -/
  | computes
  /-- It makes something that has its operands in it: `[a]`, `{ a }`. -/
  | makes
  /-- It gives something that one gets to from its operands, or something new that has them in it: `m.get(k)`, the iterator of `a`. -/
  | finds
  /-- It makes a function. -/
  | closes
  /-- It makes a function that has an object of this render in it. Only the check says so: whoever says what an instruction is says `closes`. -/
  | captures
  /-- It makes an element: JSX. -/
  | shows
  /-- It changes its first operand: `a.b = c`. -/
  | stores
  /-- It calls something that is no hook. -/
  | calls
  /-- It calls a hook. -/
  | hook
  /-- It calls a hook that keeps what it gets for anybody to change: `useRef`. -/
  | lends
deriving DecidableEq, Repr, Inhabited

/-- A call of a hook: React does the work, and the rules for a render don't hold for what it does. -/
def Role.isHook : Role → Bool
  | .hook | .lends => true
  | _ => false

/-- What React is for a program. -/
structure React (M : Meaning) where
  /-- The functions that it renders. -/
  component : M.Fn → Bool
  /-- In both worlds it begins to render a component, and it's the same instance of the same one. -/
  near : M.World → M.World → Prop

section
variable {M : Meaning} {F : Form M} (mem : Memory M) (P : Program F)

/-! ## The runs -/

abbrev State := Conf F × Past mem

/-- The step that comes next as the program is written. -/
def Writes (c c' : Conf F) : Prop := step P c = .next c' ∨ ∃ g k x, step P c = .needs g k ∧ k x = some c'

variable {mem}

/-- What comes next when objects may be reused, one thing at a time. -/
inductive Step : State (F := F) mem → State (F := F) mem → Prop where
  | writes {c o c'} (h : Writes P c c') (hk : o.Leaves c c') : Step (c, o) (c', o.after P c)
  | reuses {f p w w' below o call calls s} (hc : o.calls = call :: calls) (h : o.Replaces s call f w w') :
      Step (⟨.function f p w, below⟩, o) (⟨.function f (F.map (mem.onValue s) p) w', below.map (·.on mem s)⟩, o.with s call calls)

/-- What can come later. -/
inductive After : State (F := F) mem → State (F := F) mem → Prop where
  | here {x} : After x x
  | more {x y z} (h : After x y) (hs : Step P y z) : After x z

/-- Nobody changes this object from here on. -/
def Fixed (x : State (F := F) mem) (r : mem.Ref) : Prop := ∀ y, After P x y → ∀ c, Writes P y.1 c → mem.cell (c.world mem) r = mem.cell (y.1.world mem) r

variable (mem) in
/-- What one can get to from these values. -/
def Reach (w : M.World) (vs : List M.Value) (r : mem.Ref) : Prop :=
  ∀ S : mem.Ref → Prop, (∀ r x, S r → mem.cell w r = some x → Only mem.onCell S x) → (∀ v ∈ vs, Only mem.onValue S v) → S r

/-! ## What is remembered of a run -/

/-- Of a call that is running. -/
structure Note {M : Meaning} (mem : Memory M) (F : Form M) where
  fn : M.Fn
  /-- What it has made itself, and not a hook that it called. -/
  own : mem.Ref → Prop
  /-- When it began, or when its last hook ended. -/
  since : State (F := F) mem
  /-- Its instruction that is running: the place, the operands, and when it began. -/
  now : Option (F.Place × List M.Value × State (F := F) mem)

theorem After.trans {P : Program F} {x y z : State (F := F) mem} (h : After P x y) (h' : After P y z) : After P x z := by
  induction h' with
  | here => exact h
  | more _ hs ih => exact ih.more hs

variable (role : M.Fn → F.Place → Role)

/-- Its instruction has ended, and `x` is where the call goes on. -/
def Note.done (n : Note mem F) (x : State (F := F) mem) : Note mem F := match n.now with
  | none => n
  | some (p, vs, y) => match role n.fn p with
    | .hook => { n with now := none, since := x }
    | .lends => { n with now := none, since := x, own := fun r => n.own r ∧ ¬Reach mem (y.1.world mem) vs r }
    | _ => { n with now := none, own := with_ mem n.own (y.1.world mem) (x.1.world mem) }

/-- The calls that are running after a step from `x` to `x'`, the innermost first. -/
def notes (x x' : State (F := F) mem) (ns : List (Note mem F)) : List (Note mem F) := match x.1.now, ns with
  | .function f p _, n :: ns => match F.turn (P f) p with
    | .runs _ vs => { n with now := some (p, vs, x) } :: ns
    | .ends _ => ns
    | _ => n :: ns
  | .function _ _ _, [] => []
  | .instr g, ns => match M.step g with
    | .calls f _ _ => ⟨f, fun _ => False, x', none⟩ :: ns
    | .ends _ _ => match x.1.below, ns with
      | .function _ _ :: _, n :: ns => n.done role x' :: ns
      | _, ns => ns
    | _ => ns

/-- A run that comes to this state, with what is remembered of it. -/
inductive Told (g : M.Going) : State (F := F) mem → List (Note mem F) → Prop where
  | start : Told g (⟨.instr g, []⟩, .none mem) []
  | writes {c o c' ns} (h : Told g (c, o) ns) (hs : Writes P c c') (hk : o.Leaves c c') : Told g (c', o.after P c) (notes P role (c, o) (c', o.after P c) ns)
  | reuses {f p w w' below o call calls s ns} (h : Told g (⟨.function f p w, below⟩, o) ns) (hc : o.calls = call :: calls) (hs : o.Replaces s call f w w') :
      Told g (⟨.function f (F.map (mem.onValue s) p) w', below.map (·.on mem s)⟩, o.with s call calls) ns

theorem Told.after {g : M.Going} {x : State (F := F) mem} {ns : List (Note mem F)} (h : Told P role g x ns) : After P (⟨.instr g, []⟩, .none mem) x := by
  induction h with
  | start => exact .here
  | writes _ hs hk ih => exact ih.more (.writes hs hk)
  | reuses _ hc hs ih => exact ih.more (.reuses hc hs)

/-! ## What is rendered in a run -/

/-- A component is running. -/
def running (component : M.Fn → Bool) (below : List (Layer F)) : Bool := below.any fun
  | .function f _ => component f
  | .instr _ => false

/-- What was rendered so far, after a step from `c`, the last one first: the world that each component began in, and the calls of components and hooks in it, in their order. When no
component is running, a call is one that React renders. -/
def rendered (component render : M.Fn → Bool) (c : Conf F) (l : List (M.World × List M.Fn)) : List (M.World × List M.Fn) := match c.now with
  | .function _ _ _ => l
  | .instr g => match M.step g with
    | .calls f _ w =>
      let fs := if render f then [f] else []
      match running component c.below, l with
      | true, (u, hs) :: l => (u, hs ++ fs) :: l
      | _, _ => (w, fs) :: l
    | _ => l

/-- A run that comes to this state, with what was rendered on the way. -/
inductive Renders (component render : M.Fn → Bool) (g : M.Going) : State (F := F) mem → List (M.World × List M.Fn) → Prop where
  | start : Renders component render g (⟨.instr g, []⟩, .none mem) []
  | writes {c o c' l} (h : Renders component render g (c, o) l) (hs : Writes P c c') (hk : o.Leaves c c') : Renders component render g (c', o.after P c) (rendered component render c l)
  | reuses {f p w w' below o call calls s l} (h : Renders component render g (⟨.function f p w, below⟩, o) l) (hc : o.calls = call :: calls) (hs : o.Replaces s call f w w') :
      Renders component render g (⟨.function f (F.map (mem.onValue s) p) w', below.map (·.on mem s)⟩, o.with s call calls) l

/-! ## The rules -/

variable (mem) in
/-- A run is at `x`, and an instruction that calls no hook is running in the render `n`, one of those that are running: the place where it began, its operands, and the state then. -/
structure Works (role : M.Fn → F.Place → Role) (render : M.Fn → Bool) (g : M.Going) (x : State (F := F) mem) (ns : List (Note mem F)) (n : Note mem F) (p : F.Place)
    (vs : List M.Value) (y : State (F := F) mem) : Prop where
  told : Told P role g x ns
  note : n ∈ ns
  render : render n.fn
  now : n.now = some (p, vs, y)
  noHook : (role n.fn p).isHook = false

/-- The rules that the theorem about the blocks relies on. What each of them says is in `Rule.Says`. -/
inductive Rule where
  /-- "Components must be idempotent", "Props and state are immutable": a render looks only at what nobody changes, from its beginning on, or from when it came from a hook, and at what it
  has made itself. So it reads no variable of the module that is changed some day, and no ref. Whoever changes something looks at it, so a render changes only what it has made itself
  (`Kept.changes`). -/
  | looks
  /-- What makes something, or only looks, changes nothing that was there, and `a.b = c` only `a`: a getter, `valueOf` and the like have no effects. -/
  | quiet
  /-- What one reads was there before. -/
  | reads
  /-- What one computes is no object. That's a fact about the language. -/
  | computes
  /-- What one makes is new: `[a]`, `{ a }`, a function. So is that. -/
  | makes
  /-- A function has in it what it captured. That's one, too. -/
  | closes
  /-- "Values are immutable after being passed to JSX", "Return values and arguments to Hooks are immutable": nobody changes what a render has made and gives to one of these. -/
  | given
  /-- Nobody changes an element, or a function that a render has made. -/
  | elements
  /-- When a render has ended, nobody changes what it has made. It gave it to React or to another component, or nobody has it. -/
  | ended
  /-- "Never call component functions directly", "Only call Hooks at the top level": in a render nobody calls a component or a hook, but the render itself with an instruction for it. -/
  | alone
  /-- "Only call Hooks from React functions": nobody calls a component or a hook, unless React is rendering. -/
  | called
  /-- "Only call Hooks at the top level": when React renders a component again, the same hooks are called in the same order. It knows them by that. -/
  | order
  /-- A render asks the outside for nothing. -/
  | asks
  /-- "Side effects must run outside of render": after an instruction that calls no hook everything beside the objects is as it was, and the same one is running. -/
  | rest
  /-- To its instructions it makes no difference who called a component. -/
  | meets
deriving DecidableEq, Repr

/-- What a rule says of `P` when `g` uses it. -/
def Rule.Says (A : Footing mem) (render : M.Fn → Bool) (R : React M) (g : M.Going) : Rule → Prop
  | .looks => ∀ {x ns n p vs y g'}, Works mem P role render g x ns n p vs y → x.1.now = .instr g' →
    A.sees (fun r => (mem.Has (n.since.1.world mem) r ∧ ¬n.own r ∧ Fixed P n.since r) ∨ n.own r ∨ mem.New (y.1.world mem) (x.1.world mem) r) g'
  | .quiet => ∀ {x ns n p vs y c}, Works mem P role render g x ns n p vs y → role n.fn p ≠ .calls → Writes P x.1 c → ∀ r, mem.Has (x.1.world mem) r →
    mem.cell (c.world mem) r ≠ mem.cell (x.1.world mem) r → mem.New (y.1.world mem) (x.1.world mem) r ∨
      role n.fn p = .stores ∧ ∃ v, vs.head? = some v ∧ Occurs mem.onValue v r
  | .reads => ∀ {x ns n p vs y g' v w}, Works mem P role render g x (n :: ns) n p vs y → role n.fn p = .reads → x.1.now = .instr g' → M.step g' = .ends (.value v) w →
    Only mem.onValue (mem.Has (y.1.world mem)) v
  | .computes => ∀ {x ns n p vs y g' v w}, Works mem P role render g x (n :: ns) n p vs y → role n.fn p = .computes → x.1.now = .instr g' → M.step g' = .ends (.value v) w →
    Only mem.onValue (fun _ => False) v
  | .makes => ∀ {x ns n p vs y g' v w}, Works mem P role render g x (n :: ns) n p vs y → role n.fn p = .makes ∨ role n.fn p = .closes ∨ role n.fn p = .captures → x.1.now = .instr g' →
    M.step g' = .ends (.value v) w → Only mem.onValue (mem.New (y.1.world mem) w) v
  | .closes => ∀ {x ns n p vs y g' v w}, Works mem P role render g x (n :: ns) n p vs y → role n.fn p = .closes ∨ role n.fn p = .captures → x.1.now = .instr g' →
    M.step g' = .ends (.value v) w → ∀ u ∈ vs, Only mem.onValue (Reach mem w [v]) u
  | .given => ∀ {f p w b o ns n op vs c}, Told (mem := mem) P role g (⟨.function f p w, b⟩, o) (n :: ns) → render f → F.turn (P f) p = .runs op vs →
    role f p = .shows ∨ role f p = .hook → Writes P ⟨.function f p w, b⟩ c → ∀ r, n.own r → Reach mem w vs r → Fixed P (c, o.after P ⟨.function f p w, b⟩) r
  | .elements => ∀ {x ns n p vs y g' e w c}, Works mem P role render g x (n :: ns) n p vs y → role n.fn p = .shows ∨ role n.fn p = .closes → x.1.now = .instr g' →
    M.step g' = .ends e w → Writes P x.1 c → x.2.Leaves x.1 c → ∀ r, mem.New (y.1.world mem) w r → Fixed P (c, x.2.after P x.1) r
  | .ended => ∀ {f p w b o ns n e c}, Told (mem := mem) P role g (⟨.function f p w, b⟩, o) (n :: ns) → render f → F.turn (P f) p = .ends e →
    Writes P ⟨.function f p w, b⟩ c → ∀ r, n.own r → Fixed P (c, o.after P ⟨.function f p w, b⟩) r
  | .alone => ∀ {x ns n p vs y g' f us w}, Works mem P role render g x ns n p vs y → x.1.now = .instr g' → M.step g' = .calls f us w → ¬render f
  | .called => ∀ {x l}, Renders (mem := mem) P R.component render g x l → ∀ a ∈ l, a.2 ≠ [] → R.near a.1 a.1
  | .order => ∀ {x l}, Renders (mem := mem) P R.component render g x l → ∀ a ∈ l, ∀ b ∈ l, R.near a.1 b.1 → a.2 <+: b.2 ∨ b.2 <+: a.2
  | .asks => ∀ {x ns n p vs y g' k}, Works mem P role render g x ns n p vs y → x.1.now = .instr g' → M.step g' ≠ .needs k
  | .rest => ∀ {x ns n p vs y g' e w}, Works mem P role render g x (n :: ns) n p vs y → x.1.now = .instr g' → M.step g' = .ends e w → mem.rest w = mem.rest (y.1.world mem)
  | .meets => ∀ {f p p' w w' b b' o o'}, After (mem := mem) P (⟨.instr g, []⟩, .none mem) (⟨.function f p w, b⟩, o) →
    After P (⟨.function f p w, b⟩, o) (⟨.function f p' w', b'⟩, o') → render f → A.meets id (mem.rest w) (mem.rest w')

/-- `P` keeps the rules when `g` uses it. -/
def Kept (A : Footing mem) (render : M.Fn → Bool) (R : React M) (g : M.Going) : Prop := ∀ r : Rule, r.Says P role A render R g

end

end ReactCompiler.Rules
