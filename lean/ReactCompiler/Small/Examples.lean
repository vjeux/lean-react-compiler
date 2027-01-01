import ReactCompiler.Blocks.Checked
import ReactCompiler.Small.Outcomes

/-!
# Programs that are right, and programs that are wrong

In the small language, with all their runs looked at:

- For each rule a program that keeps all others, whose blocks the check accepts, and that isn't safe when it remembers them (`Needs`). So none of the rules can go.
- Programs that keep all rules, and that aren't safe. So the check refuses each of them, whatever guide it gets (`Wrong.refused`).
- The three components of the README. They keep all rules, and the check accepts them, so everything that `Blocks.check_safe` asks for can be met. They are safe, and two of them aren't exact.

Function 0 is whoever uses the component. React renders function 1. A comment has each function as it would be in JavaScript, where `cached([x], …)` is a block that depends on `x`.
-/

namespace ReactCompiler.Small.Examples

open Code Tree Rules Blocks

/-! ## How they are written -/

def var (x : Nat) : ReactCompiler.Place := { id := x }

/-- `x = op(args)` -/
def set (x : Nat) (op : Op) (args : List Nat) : Stmt Op Unit := .instr { lvalue := some (var x), value := .action (.op op (args.map var)) }

/-- The same, where React has got by now what is in these variables. -/
def later (ys : List Nat) : Stmt Op Unit → Stmt Op Unit
  | .instr i => .instr { i with value := match i.value with
    | .action (.op op args k xs) => .action (.op op (args.map fun y => { y with given := ys.contains y.decl }) k xs)
    | v => v }
  | s => s

/-- `x = y` -/
def copy (x y : Nat) : Stmt Op Unit := .instr { lvalue := none, value := .action (.store .reassign (var x) (var y)) }

def ret (x : Nat) : Stmt Op Unit := .terminal (.return (var x))
def if_ (x : Nat) (yes no : List (Stmt Op Unit)) : Stmt Op Unit := .terminal (.if () (var x) yes (some no))
def while_ (x : Nat) (body : List (Stmt Op Unit)) : Stmt Op Unit := .terminal (.while () (.action (.load (var x))) body)

/-- A block with its number, what it depends on, and what it gives. -/
def block (id : Nat) (deps gives : List Nat) (body : List (Stmt Op Unit)) : Stmt Op Unit :=
  .scope { id, dependencies := deps.map fun x => { place := var x }, reassignments := gives.map var } body

/-- Code that belongs together and isn't remembered. -/
def together (id : Nat) (body : List (Stmt Op Unit)) : Stmt Op Unit := .prunedScope { id } body

def fn (params : List Nat) (body : List (Stmt Op Unit)) : Tree.Function Op Unit := { params := params.map fun x => { place := var x }, body }

/-- React renders the component: `x = C(args)`. -/
def rendering (x : Nat) (args : List Nat) : List (Stmt Op Unit) := [set 90 (.react (some 0)) [], set x (.call 1) args, set 91 (.react none) []]

def usual : Op → Role
  | .make | .empty => .makes
  | .jsx => .shows
  | .closure => .closes
  | .put _ => .stores
  | .call _ | .print | .name | .react _ => .calls
  | .state | .effect => .hook
  | .get _ | .who | .ask => .reads
  | .lit _ | .is | .over => .computes

/-- The guide of a small function: of which regions the objects in a variable can be, of which ones all are that one gets to from the objects of a region, which variables belong to a block,
and all regions. -/
def knows (has holds : List (Nat × List Nat)) (home : List (Nat × Nat)) (all : List Nat) : Guide Op Unit where
  has x := (has.lookup x).getD []
  holds b := if b = 1 then all else (holds.lookup b).getD []
  home x := home.lookup x

/-- There are no objects, and variable 1 belongs to block 2. -/
def plainly : Guide Op Unit := knows [] [] [(1, 2)] [0, 1, 2]

structure Example where
  functions : List (Tree.Function Op Unit)
  role : Op → Role := usual
  /-- The components and hooks. -/
  renders : List Nat := [1]
  guide : Nat → Guide Op Unit := fun _ => plainly
  /-- The logs that it can have as it is written, when this was heard from outside. -/
  logs : List Num → List (List Value)
  /-- What comes from outside in the run that remembers. -/
  heard : List Num := []

namespace Example

variable (E : Example)

def program : Prog := fun f => E.functions.getD f (fn [] [])
def render (f : Nat) : Bool := E.renders.contains f
def react : React lang := reacts E.render

def roles : Nat → Action Op → Role := fun _ a => match a with
  | .op o _ _ _ => E.role o
  | _ => .reads

abbrev roleOf : Nat → Place → Role := roleAt (M := lang) E.roles

end Example

/-- Whoever calls function 0. -/
def user : Going := ⟨.run (.call 0) [], .empty⟩

/-! ## What one can compute of them -/

def rules : List Rule := [.looks, .quiet, .reads, .computes, .makes, .closes, .given, .elements, .ended, .alone, .called, .order, .asks, .rest, .meets]

theorem mem_rules (r : Rule) : r ∈ rules := by cases r <;> simp [rules]

namespace Example

/-- It keeps these rules in all its runs. -/
def keeps (E : Example) (rules : List Rule) : Bool := explore E.program E.roleOf E.render E.render .zero 400 rules 400 (begin_ user) [] []

def checked (E : Example) : Bool := E.renders.all fun f => check (E.roles f) (E.guide f) (E.program f)

/-- The other functions have no blocks. -/
def others (E : Example) : Bool := (List.range E.functions.length).all fun f => E.render f || (stmtsBlocks (E.program f).body).isEmpty

/-- When it remembers, and `same` says what the same is, it shows something else than any run of the program as it is written, in which objects may be reused. -/
def differs (E : Example) (same : Value → Value → Prop) [∀ v w, Decidable (same v w)] : Bool :=
  outcomes E.program (fun heard l => (E.logs heard).contains l) 400 [] (begin_ user) && bare (E.logs E.heard) &&
    match shows E.program E.render same 400 E.heard (⟨.instr user, []⟩, {}) with
    | some l => l.other (E.logs E.heard)
    | none => false

/-- The same when nothing is reused. Then it has these logs. -/
def differsPlain (E : Example) (logs : List Num → List (List Value)) : Bool :=
  outcome E.program (fun heard l => (logs heard).contains l) 400 [] ⟨.instr user, []⟩ && bare (logs E.heard) &&
    match shows E.program E.render Eq 400 E.heard (⟨.instr user, []⟩, {}) with
    | some l => l.other (logs E.heard)
    | none => false

/-- Its blocks are remembered. -/
abbrev Remembered (E : Example) (same : Value → Value → Prop) : Runs lang := remembering E.react E.program same

end Example

section
variable {E : Example}

theorem says {rs : List Rule} (h : E.keeps rs = true) {r : Rule} (hr : r ∈ rs) : r.Says E.program E.roleOf foot E.render E.react user := explore_says h hr

theorem near_alike {m n : Match} {u u' w w' : World} (h : likeness.world m u u') (h' : likeness.world n w w') : E.react.near u w ↔ E.react.near u' w' := by
  show near u w = true ↔ near u' w' = true
  unfold near
  rw [show u'.rest.react = u.rest.react from h.rest.react, show w'.rest.react = w.rest.react from h'.rest.react]

theorem user_whole : foot.whole user := ⟨fun _ h => (by cases h), world_whole _⟩

theorem others_plain (h : E.others = true) (f : Nat) (hf : ¬E.render f = true) : stmtsBlocks (E.program f).body = [] := by
  by_cases hl : f < E.functions.length
  · have := List.all_eq_true.1 h f (List.mem_range.2 hl)
    simp only [Bool.or_eq_true, List.isEmpty_iff] at this
    exact this.resolve_left hf
  · have : E.program f = fn [] [] := by
      unfold Example.program
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hl)]; rfl
    rw [this]; rfl

/-- What the check accepts is safe, in the small language. -/
theorem safe_of (h : Kept E.program E.roleOf foot E.render E.react user) {G : Nat → Guide Op Unit} (hc : ∀ f, E.render f = true → check (E.roles f) (G f) (E.program f) = true)
    (ho : E.others = true) : Safe mem likeness user E.program (E.Remembered Eq) :=
  check_safe footing_lawful h hc (others_plain ho) likeness_lawful sweeps near_alike user_whole

theorem not_safe {same : Value → Value → Prop} [∀ v w, Decidable (same v w)] (h : E.differs same = true) : ¬Safe mem likeness user E.program (E.Remembered same) := by
  unfold Example.differs at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  split at h₃
  · next l hl => exact wrong h₁ hl h₂ h₃
  · cases h₃

theorem not_exact_of {logs : List Num → List (List Value)} (h : E.differsPlain logs = true) : ¬Exact likeness user E.program (E.Remembered Eq) := by
  unfold Example.differsPlain at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  split at h₃
  · next l hl => exact not_exact h₁ hl h₂ h₃
  · cases h₃

/-- This program keeps all rules but `r`, which it breaks. The check accepts its blocks, and it isn't safe when it remembers them. So nobody can do without the rule. -/
structure Needs (E : Example) (r : Rule) : Prop where
  keeps : ∀ r' ≠ r, r'.Says E.program E.roleOf foot E.render E.react user
  breaks : ¬r.Says E.program E.roleOf foot E.render E.react user
  checked : ∀ f, E.render f = true → check (E.roles f) (E.guide f) (E.program f) = true
  not_safe : ¬Safe mem likeness user E.program (E.Remembered Eq)

theorem needs_of {r : Rule} (h : (E.keeps (rules.filter (· ≠ r)) && E.checked && E.others && E.differs Eq) = true) : Needs E r := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  have hk : ∀ r' ≠ r, r'.Says E.program E.roleOf foot E.render E.react user := fun r' hr => says h₁ (List.mem_filter.2 ⟨mem_rules r', decide_eq_true hr⟩)
  have hc : ∀ f, E.render f = true → check (E.roles f) (E.guide f) (E.program f) = true := fun f hf => List.all_eq_true.1 h₂ f (List.contains_iff_mem.1 hf)
  exact ⟨hk, fun hr => not_safe h₄ (safe_of (fun r' => if h : r' = r then h ▸ hr else hk r' h) hc h₃), hc, not_safe h₄⟩

/-- This program keeps all rules, and it isn't safe when it remembers its blocks. -/
structure Wrong (E : Example) : Prop where
  kept : Kept E.program E.roleOf foot E.render E.react user
  others : E.others = true
  not_safe : ¬Safe mem likeness user E.program (E.Remembered Eq)

theorem wrong_of (h : (E.keeps rules && E.others && E.differs Eq) = true) : Wrong E := by
  simp only [Bool.and_eq_true] at h
  exact ⟨fun r => says h.1.1 (mem_rules r), h.1.2, not_safe h.2⟩

/-- The check refuses it, whatever the guide says. -/
theorem Wrong.refused (h : Wrong E) (G : Nat → Guide Op Unit) : ¬∀ f, E.render f = true → check (E.roles f) (G f) (E.program f) = true := fun hc => h.not_safe (safe_of h.kept hc h.others)

end

/-! ## For each rule one that breaks it -/

/-- ```
main: o = {0: 0}; print(C(o)); o[0] = 1; print(C(o))
C(o): y = cached([o], o[0]); return y
``` -/
def looks : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 .make [0]] ++ rendering 2 [1] ++ [set 3 .print [2], set 4 (.lit .one) [], set 5 (.put 0) [1, 4]] ++ rendering 6 [1] ++ [set 7 .print [6]]),
    fn [0] [block 2 [0] [1] [set 1 (.get 0) [0]], ret 1]]
  logs _ := [[.num .zero, .num .one]]

theorem looks_needed : Needs looks .looks := needs_of (by decide +kernel)

/-- `f` looks as if it only read something, but it writes, as a getter can.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); y = a[0]; f(a); return y
f(a): a[0] = 1
``` -/
def quiet : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 (.get 0) [1], set 3 (.call 2) [1], ret 2],
    fn [0] [set 1 (.lit .one) [], set 2 (.put 0) [0, 1]]]
  role | .call 2 => .reads | o => usual o
  guide _ := knows [(1, [2]), (2, [2]), (3, [2])] [(2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem quiet_needed : Needs quiet .quiet := needs_of (by decide +kernel)

/-- `f` looks as if it only read something, but it makes an object.
```
main: print(C()); print(C())
C(): a = cached([], f()); y = a[0]; a[0] = 1; return y
f(): return {0: 0}
``` -/
def reads : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]] ++ rendering 3 [] ++ [set 4 .print [3]]),
    fn [] [block 2 [] [1] [set 1 (.call 2) []], set 2 (.get 0) [1], set 3 (.lit .one) [], set 4 (.put 0) [1, 3], ret 2],
    fn [] [set 0 (.lit .zero) [], set 1 .make [0], ret 1]]
  role | .call 2 => .reads | o => usual o
  guide _ := knows [(4, [0])] [(0, [0])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem reads_needed : Needs reads .reads := needs_of (by decide +kernel)

/-- `f` looks as if it computed something, but it gives back its operand.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); b = f(a); y = b[0]; b[0] = 1; return y
f(a): return a
``` -/
def computes : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 (.call 2) [1], set 3 (.get 0) [2], set 4 (.lit .one) [], set 5 (.put 0) [2, 4], ret 3],
    fn [0] [ret 0]]
  role | .call 2 => .computes | o => usual o
  guide _ := knows [(1, [2]), (5, [0])] [(0, [0]), (2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem computes_needed : Needs computes .computes := needs_of (by decide +kernel)

/-- `f` looks as if it made something, but it gives back its operand. What comes after the block belongs together, and isn't remembered.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); b = f(a); y = b[0]; b[0] = 1; return y
f(a): return a
``` -/
def makes : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], together 3 [set 2 (.call 2) [1], set 3 (.get 0) [2], set 4 (.lit .one) [], set 5 (.put 0) [2, 4]], ret 3],
    fn [0] [ret 0]]
  role | .call 2 => .makes | o => usual o
  guide _ := knows [(1, [2]), (2, [3]), (3, [2, 3]), (5, [2, 3])] [(2, [2]), (3, [2, 3])] [(1, 2)] [0, 1, 2, 3]
  logs _ := [[.num .zero, .num .zero]]

theorem makes_needed : Needs makes .makes := needs_of (by decide +kernel)

/-- It takes `new Empty(a)` for a function that captures `a`. But `a` isn't in it. So React hasn't got `a`, and the component may still change it.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); useState(new Empty(a)); y = a[0]; a[0] = 1; return y
``` -/
def closes : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 .empty [1], set 3 .state [2], later [1] (set 4 (.get 0) [1]), set 5 (.lit .one) [], later [1] (set 6 (.put 0) [1, 5]), ret 4]]
  role | .empty => .closes | o => usual o
  guide _ := knows [(1, [2]), (2, [0]), (6, [0])] [(0, [0, 2]), (2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem closes_needed : Needs closes .closes := needs_of (by decide +kernel)

/-- It changes an object that it has given to `useState`.
```
main: print(C()); print(C())
C(): a = {0: 0}; s = useState(a)[0]; y = cached([s], s[0]); a[0] = 1; return y
``` -/
def given : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]] ++ rendering 3 [] ++ [set 4 .print [3]]),
    fn [] [together 3 [set 0 (.lit .zero) [], set 1 .make [0], set 2 .state [1]], block 2 [2] [3] [set 3 (.get 0) [2]], together 3 [set 4 (.lit .one) [], set 5 (.put 0) [1, 4]], ret 3]]
  guide _ := knows [(1, [3]), (5, [3])] [(3, [3])] [(3, 2)] [0, 1, 2, 3]
  logs _ := [[.num .zero, .num .one]]

theorem given_needed : Needs given .given := needs_of (by decide +kernel)

/-- It changes an element.
```
main: print(C(0)); print(C(0))
C(x): e = cached([x], <p>{x}</p>); y = e[0]; e[0] = 1; return y
``` -/
def elements : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .jsx [0]], set 2 (.get 0) [1], set 3 (.lit .one) [], set 4 (.put 0) [1, 3], ret 2]]
  guide _ := knows [(4, [0])] [(0, [0])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem elements_needed : Needs elements .elements := needs_of (by decide +kernel)

/-- Somebody changes what it has returned.
```
main: a = C(0); print(a[0]); a[0] = 1; b = C(0); print(b[0])
C(x): a = cached([x], {0: x}); return a
``` -/
def ended : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 (.get 0) [1], set 3 .print [2], set 4 (.lit .one) [], set 5 (.put 0) [1, 4]] ++ rendering 6 [0] ++
      [set 7 (.get 0) [6], set 8 .print [7]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], ret 1]]
  guide _ := knows [(1, [2])] [(2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

theorem ended_needed : Needs ended .ended := needs_of (by decide +kernel)

/-- It calls two other components. The second time `A` isn't called, so `B` is the second call that asks React for a cache and not the third one, and gets that of `A`.
```
main: p = C(1, 0); print(p[1]); p = C(1, 1); print(p[1])
C(x, y): a = cached([x], A(x)); b = cached([y], B(y)); p = cached([a, b], <p>{a}{b}</p>); return p
A(x): r = cached([x], 1 / x); return r
B(y): r = cached([y], y === y); return r
``` -/
def alone : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .one) []] ++ rendering 2 [1, 0] ++ [set 3 (.get 1) [2], set 4 .print [3]] ++ rendering 5 [1, 1] ++ [set 6 (.get 1) [5], set 7 .print [6]]),
    fn [0, 1] [block 2 [0] [2] [set 2 (.call 2) [0]], block 3 [1] [3] [set 3 (.call 3) [1]], block 4 [2, 3] [4] [set 4 .jsx [2, 3]], ret 4],
    fn [0] [block 2 [0] [1] [set 1 .over [0]], ret 1],
    fn [0] [block 2 [0] [1] [set 1 .is [0, 0]], ret 1]]
  renders := [1, 2, 3]
  guide | 1 => knows [(2, [2]), (3, [3])] [(2, [2]), (3, [3])] [(2, 2), (3, 3), (4, 4)] [0, 1, 2, 3, 4] | _ => plainly
  logs _ := [[.bool true, .bool true]]

theorem alone_needed : Needs alone .alone := needs_of (by decide +kernel)

/-- Somebody calls it when React doesn't render. `f` throws, since React has no cache for it.
```
main: print(f(0))      (f is C)
C(x): r = cached([x], 1 / x); return r
``` -/
def called : Example where
  functions := [fn [] [set 0 (.lit .zero) [], set 1 (.call 1) [0], set 2 .print [1]], fn [0] [block 2 [0] [1] [set 1 .over [0]], ret 1]]
  logs _ := [[.num .inf]]

theorem called_needed : Needs called .called := needs_of (by decide +kernel)

/-- It calls one of two hooks.
```
main: print(C(1)); print(C(0))
C(x): if (x) r = useA(); else r = useB(); return r
useA(): r = cached([], 1); return r
useB(): r = cached([], 0); return r
``` -/
def order : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .one) []] ++ rendering 2 [1] ++ [set 3 .print [2]] ++ rendering 4 [0] ++ [set 5 .print [4]]),
    fn [0] [if_ 0 [set 1 (.call 2) []] [set 1 (.call 3) []], ret 1],
    fn [] [block 2 [] [1] [set 1 (.lit .one) []], ret 1],
    fn [] [block 2 [] [1] [set 1 (.lit .zero) []], ret 1]]
  role | .call 2 | .call 3 => .hook | o => usual o
  renders := [1, 2, 3]
  guide | 1 => knows [] [] [] [0, 1] | _ => plainly
  logs _ := [[.num .one, .num .zero]]

theorem order_needed : Needs order .order := needs_of (by decide +kernel)

/-- It asks for something from outside.
```
main: print(C()); print(C())
C(): r = cached([], ask()); return r
``` -/
def asks : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]] ++ rendering 3 [] ++ [set 4 .print [3]]), fn [] [block 2 [] [1] [set 1 .ask []], ret 1]]
  logs heard := [heard.map .num]
  heard := [.one]

theorem asks_needed : Needs asks .asks := needs_of (by decide +kernel)

/-- It prints.
```
main: C(); C()
C(): cached([], print(1))
``` -/
def rest : Example where
  functions := [fn [] (rendering 1 [] ++ rendering 2 []), fn [] [block 2 [] [] [set 1 (.lit .one) [], set 2 .print [1]]]]
  guide _ := knows [(2, [2])] [(2, [2])] [(1, 2), (2, 2)] [0, 1, 2]
  logs _ := [[.num .one, .num .one]]

theorem rest_needed : Needs rest .rest := needs_of (by decide +kernel)

/-- It asks the host for something that can change.
```
main: print(C()); name(1); print(C())
C(): r = cached([], who()); return r
``` -/
def meets : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1], set 3 (.lit .one) [], set 4 .name [3]] ++ rendering 5 [] ++ [set 6 .print [5]]), fn [] [block 2 [] [1] [set 1 .who []], ret 1]]
  logs _ := [[.num .zero, .num .one]]

theorem meets_needed : Needs meets .meets := needs_of (by decide +kernel)

/-- spec 001 FR8: none of the rules can go. -/
theorem all_needed (r : Rule) : ∃ E, Needs E r := by
  cases r with
  | looks => exact ⟨_, looks_needed⟩
  | quiet => exact ⟨_, quiet_needed⟩
  | reads => exact ⟨_, reads_needed⟩
  | computes => exact ⟨_, computes_needed⟩
  | makes => exact ⟨_, makes_needed⟩
  | closes => exact ⟨_, closes_needed⟩
  | given => exact ⟨_, given_needed⟩
  | elements => exact ⟨_, elements_needed⟩
  | ended => exact ⟨_, ended_needed⟩
  | alone => exact ⟨_, alone_needed⟩
  | called => exact ⟨_, called_needed⟩
  | order => exact ⟨_, order_needed⟩
  | asks => exact ⟨_, asks_needed⟩
  | rest => exact ⟨_, rest_needed⟩
  | meets => exact ⟨_, meets_needed⟩

/-! ## Wrong blocks

These keep all rules, and come out wrong all the same. So no guide can make the check accept them. -/

/-- It changes the object of a block after it.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); y = a[0]; a[0] = 1; return y
``` -/
def changesLater : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 (.get 0) [1], set 3 (.lit .one) [], set 4 (.put 0) [1, 3], ret 2]]
  logs _ := [[.num .zero, .num .zero]]

theorem changesLater_wrong : Wrong changesLater := wrong_of (by decide +kernel)
example (G : Nat → Guide Op Unit) : ¬∀ f, changesLater.render f = true → check (changesLater.roles f) (G f) (changesLater.program f) = true := changesLater_wrong.refused G

/-- The same, and it says that React has got the object.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); y = a[0]; a[0] = 1; return y
``` -/
def claims : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], later [1] (set 2 (.get 0) [1]), set 3 (.lit .one) [], later [1] (set 4 (.put 0) [1, 3]), ret 2]]
  logs _ := [[.num .zero, .num .zero]]

theorem claims_wrong : Wrong claims := wrong_of (by decide +kernel)

/-- A block changes an object from before it.
```
main: print(C(0)); print(C(0))
C(x): a = {0: 0}; cached([x], a[0] = 1); y = a[0]; return y
``` -/
def changesEarlier : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [set 1 (.lit .zero) [], set 2 .make [1], block 2 [0] [] [set 3 (.lit .one) [], set 4 (.put 0) [2, 3]], set 5 (.get 0) [2], ret 5]]
  logs _ := [[.num .one, .num .one]]

theorem changesEarlier_wrong : Wrong changesEarlier := wrong_of (by decide +kernel)

/-- A block reads something that it doesn't depend on.
```
main: print(C(0)); print(C(1))
C(x): y = cached([], 1 / x); return y
``` -/
def forgets : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .one) []] ++ rendering 2 [0] ++ [set 3 .print [2]] ++ rendering 4 [1] ++ [set 5 .print [4]]),
    fn [0] [block 2 [] [1] [set 1 .over [0]], ret 1]]
  logs _ := [[.num .inf, .num .one]]

theorem forgets_wrong : Wrong forgets := wrong_of (by decide +kernel)

/-- A block reads a variable that it writes, but not always.
```
main: print(C(0, 1)); print(C(0, 0))
C(x, p): y = p; z = cached([x], { if (x) y = x; z = y }); return z
``` -/
def writesSometimes : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .one) []] ++ rendering 2 [0, 1] ++ [set 3 .print [2]] ++ rendering 4 [0, 0] ++ [set 5 .print [4]]),
    fn [0, 1] [copy 2 1, block 2 [0] [3] [if_ 0 [copy 2 0] [], copy 3 2], ret 3]]
  logs _ := [[.num .one, .num .zero]]

theorem writesSometimes_wrong : Wrong writesSometimes := wrong_of (by decide +kernel)

/-- A block doesn't give what somebody reads after it. When it's skipped, there is no `a`.
```
main: print(C(0)); print(C(0))
C(x): cached([x], a = {0: x}); y = a[0]; return y
``` -/
def keepsBack : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [] [set 1 .make [0]], set 2 (.get 0) [1], ret 2]]
  logs _ := [[.num .zero, .num .zero]]

theorem keepsBack_wrong : Wrong keepsBack := wrong_of (by decide +kernel)

/-- A block writes what it depends on. The cache has what it is at the end.
```
main: print(C(0)); print(C(Infinity))
C(x): x = cached([x], 1 / x); return x
``` -/
def writesItsOwn : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .inf) []] ++ rendering 2 [0] ++ [set 3 .print [2]] ++ rendering 4 [1] ++ [set 5 .print [4]]),
    fn [0] [block 2 [0] [0] [set 0 .over [0]], ret 0]]
  logs _ := [[.num .inf, .num .zero]]

theorem writesItsOwn_wrong : Wrong writesItsOwn := wrong_of (by decide +kernel)

/-- Two blocks have the same number.
```
main: p = C(1, 1); print(p[1])
C(x, y): a = cached([x], 1 / x); b = cached([y], y === y); return {0: a, 1: b}
``` -/
def sameNumber : Example where
  functions := [fn [] ([set 1 (.lit .one) []] ++ rendering 2 [1, 1] ++ [set 3 (.get 1) [2], set 4 .print [3]]),
    fn [0, 1] [block 2 [0] [2] [set 2 .over [0]], block 2 [1] [3] [set 3 .is [1, 1]], set 4 .make [2, 3], ret 4]]
  logs _ := [[.bool true]]

theorem sameNumber_wrong : Wrong sameNumber := wrong_of (by decide +kernel)

/-- A block calls a hook. The second time `useA` isn't called, so `useB` gets its cache.
```
main: p = C(1, 0); print(p[1]); p = C(1, 1); print(p[1])
C(x, y): a = cached([x], useA(x)); b = useB(y); return {0: a, 1: b}
useA(x): r = cached([x], 1 / x); return r
useB(y): r = cached([y], y === y); return r
``` -/
def hookInside : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .one) []] ++ rendering 2 [1, 0] ++ [set 3 (.get 1) [2], set 4 .print [3]] ++ rendering 5 [1, 1] ++ [set 6 (.get 1) [5], set 7 .print [6]]),
    fn [0, 1] [block 2 [0] [2] [set 2 (.call 2) [0]], set 3 (.call 3) [1], set 4 .make [2, 3], ret 4],
    fn [0] [block 2 [0] [1] [set 1 .over [0]], ret 1],
    fn [0] [block 2 [0] [1] [set 1 .is [0, 0]], ret 1]]
  role | .call 2 | .call 3 => .hook | o => usual o
  renders := [1, 2, 3]
  logs _ := [[.bool true, .bool true]]

theorem hookInside_wrong : Wrong hookInside := wrong_of (by decide +kernel)

/-- A block is in a loop that runs twice. As it is written, two objects of one render are never the same.
```
main: print(C())
C(): go = 1; again = 1; old = 1; while (go) { a = cached([], {}); same = a === old; old = a; go = again; again = 0 } return same
``` -/
def inLoop : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]]),
    fn [] [set 0 (.lit .one) [], set 1 (.lit .one) [], set 2 (.lit .one) [],
      while_ 0 [block 2 [] [3] [set 3 .make []], set 4 .is [3, 2], copy 2 3, copy 0 1, set 1 (.lit .zero) []], ret 4]]
  logs _ := [[.bool false]]

theorem inLoop_wrong : Wrong inLoop := wrong_of (by decide +kernel)

/-- A hook lets anybody change the object of a block, and somebody does when the render has ended.
```
main: p = C(); print(p[0]); r = p[1]; r[0] = 1; p = C(); print(p[0])
C(): a = cached([], {0: 0}); y = a[0]; r = useRef(a).current; return {0: y, 1: r}
``` -/
def lent : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 (.get 0) [1], set 3 .print [2], set 4 (.get 1) [1], set 5 (.lit .one) [], set 6 (.put 0) [4, 5]] ++ rendering 7 [] ++
      [set 8 (.get 0) [7], set 9 .print [8]]),
    fn [] [block 2 [] [1] [set 0 (.lit .zero) [], set 1 .make [0]], set 2 (.get 0) [1], set 3 .state [1], set 4 .make [2, 3], ret 4]]
  role | .state => .lends | o => usual o
  logs _ := [[.num .zero, .num .zero]]

theorem lent_wrong : Wrong lent := wrong_of (by decide +kernel)

/-- It throws the object of a block, and changes it where it catches it.
```
main: print(C()); print(C())
C(): a = cached([], {0: 0}); y = a[0]; try { throw a } catch (e) { e[0] = 1 } return y
``` -/
def caught : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]] ++ rendering 3 [] ++ [set 4 .print [3]]),
    fn [] [block 2 [] [1] [set 0 (.lit .zero) [], set 1 .make [0]], set 2 (.get 0) [1],
      .terminal (.try [.terminal (.throw (var 1))] (some (var 3)) [set 4 (.lit .one) [], set 5 (.put 0) [3, 4]]), ret 2]]
  logs _ := [[.num .zero, .num .zero]]

theorem caught_wrong : Wrong caught := wrong_of (by decide +kernel)

/-! ## The components of the README -/

/-- ```
main: print(C(0)); print(C(-0))
C(x): box = cached([x], {0: x}); return 1 / box[0]
``` -/
def zero : Example where
  functions := [fn [] ([set 0 (.lit .zero) [], set 1 (.lit .negZero) []] ++ rendering 2 [0] ++ [set 3 .print [2]] ++ rendering 4 [1] ++ [set 5 .print [4]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 (.get 0) [1], set 3 .over [2], ret 3]]
  guide _ := knows [(1, [2]), (2, [2]), (3, [2])] [(2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .inf, .num .negInf]]

/-- ```
main: print(C()); print(C())
C(): box = cached([], {0: 1}); first = useState(box)[0]; return first === box
``` -/
def same : Example where
  functions := [fn [] (rendering 1 [] ++ [set 2 .print [1]] ++ rendering 3 [] ++ [set 4 .print [3]]),
    fn [] [block 2 [] [1] [set 0 (.lit .one) [], set 1 .make [0]], set 2 .state [1], set 3 .is [2, 1], ret 3]]
  guide _ := knows [(1, [2]), (3, [2])] [(2, [2])] [(0, 2), (1, 2)] [0, 1, 2]
  logs _ := [[.bool true, .bool true], [.bool true, .bool false]]

/-- ```
main: C(); C()
C(): box = cached([], {0: 1}); useEffect(() => print(1), [box])
``` -/
def effect : Example where
  functions := [fn [] (rendering 1 [] ++ rendering 2 []), fn [] [block 2 [] [1] [set 0 (.lit .one) [], set 1 .make [0]], set 2 .effect [1]]]
  guide _ := knows [(1, [2])] [(2, [2])] [(0, 2), (1, 2)] [0, 1, 2]
  logs _ := [[.num .one], [.num .one, .num .one]]

/-- It gives back a function that has an object of this render. `f` is what that function does.
```
main: g = C(0); g(); g = C(0); g()
C(x): a = cached([x], {0: x}); g = cached([a], () => f(a)); return g
f(a): print(a[0])
``` -/
def handler : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 (.call 2) [1]] ++ rendering 3 [0] ++ [set 4 (.call 2) [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], block 3 [1] [2] [set 2 .closure [1]], ret 2],
    fn [0] [set 1 (.get 0) [0], set 2 (.get 0) [1], set 3 .print [2]]]
  guide _ := knows [(1, [2]), (2, [2, 3])] [(2, [2]), (3, [2, 3])] [(1, 2), (2, 3)] [0, 1, 2, 3]
  logs _ := [[.num .zero, .num .zero]]

/-- An object that has one of another block in it is changed again. `b` is changed, and `a` isn't.
```
main: b = C(0); print(b[0][0]); b = C(0); print(b[0][0])
C(x): a = cached([x], {0: x}); b = cached([a], { b = {}; b[0] = a; b[0] = a }); return b
``` -/
def nested : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 (.get 0) [1], set 3 (.get 0) [2], set 4 .print [3]] ++ rendering 5 [0] ++
      [set 6 (.get 0) [5], set 7 (.get 0) [6], set 8 .print [7]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], block 3 [1] [2] [set 2 .make [1], set 3 (.put 0) [2, 1], set 4 (.put 0) [2, 1]], ret 2]]
  guide _ := knows [(1, [2]), (2, [3]), (3, [2, 3]), (4, [2, 3])] [(2, [2]), (3, [2, 3])] [(1, 2), (2, 3), (3, 3), (4, 3)] [0, 1, 2, 3]
  logs _ := [[.num .zero, .num .zero]]

/-- An unknown function gets an object of a block, which React has got by then: `f` can't change it any more.
```
main: print(C(0)); print(C(0))
C(x): a = cached([x], {0: x}); useState(a); return f(a)
f(a): return a[0]
``` -/
def handed : Example where
  functions := [fn [] ([set 0 (.lit .zero) []] ++ rendering 1 [0] ++ [set 2 .print [1]] ++ rendering 3 [0] ++ [set 4 .print [3]]),
    fn [0] [block 2 [0] [1] [set 1 .make [0]], set 2 .state [1], later [1] (set 3 (.call 2) [1]), ret 3],
    fn [0] [set 1 (.get 0) [0], ret 1]]
  guide _ := knows [(1, [2]), (3, [0])] [(0, [0]), (2, [2])] [(1, 2)] [0, 1, 2]
  logs _ := [[.num .zero, .num .zero]]

/-- It keeps all rules, and the check accepts it. -/
theorem right_of {E : Example} (h : (E.keeps rules && E.checked && E.others) = true) :
    Kept E.program E.roleOf foot E.render E.react user ∧ Safe mem likeness user E.program (E.Remembered Eq) := by
  simp only [Bool.and_eq_true] at h
  have hk : Kept E.program E.roleOf foot E.render E.react user := fun r => says h.1.1 (mem_rules r)
  exact ⟨hk, safe_of hk (fun f hf => List.all_eq_true.1 h.1.2 f (List.contains_iff_mem.1 hf)) h.2⟩

/-- spec 001 FR2: with what is the same as `Object.is` has it. -/
theorem zero_safe : Safe mem likeness user zero.program (zero.Remembered Eq) := (right_of (by decide +kernel)).2

/-- spec 001 FR5: with `===`, as the real compiler does it, it shows `Infinity` twice. -/
theorem zero_not_safe : ¬Safe mem likeness user zero.program (zero.Remembered fun v w => v.is w = true) := not_safe (by decide +kernel)

theorem same_safe : Safe mem likeness user same.program (same.Remembered Eq) := (right_of (by decide +kernel)).2

/-- spec 001 FR3: as it is written, it shows `true` and then `false`. -/
theorem same_not_exact : ¬Exact likeness user same.program (same.Remembered Eq) := not_exact_of (logs := fun _ => [[.bool true, .bool false]]) (by decide +kernel)

theorem nested_safe : Safe mem likeness user nested.program (nested.Remembered Eq) := (right_of (by decide +kernel)).2

theorem handed_safe : Safe mem likeness user handed.program (handed.Remembered Eq) := (right_of (by decide +kernel)).2

theorem handler_safe : Safe mem likeness user handler.program (handler.Remembered Eq) := (right_of (by decide +kernel)).2

theorem effect_safe : Safe mem likeness user effect.program (effect.Remembered Eq) := (right_of (by decide +kernel)).2

/-- As it is written, the effect runs twice. -/
theorem effect_not_exact : ¬Exact likeness user effect.program (effect.Remembered Eq) := not_exact_of (logs := fun _ => [[.num .one, .num .one]]) (by decide +kernel)

end ReactCompiler.Small.Examples
