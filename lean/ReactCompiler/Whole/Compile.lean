import Facts.Pages.Waits
import ReactCompiler.Code.Compile
import ReactCompiler.Whole.Find

/-!
# A whole page

With all the JavaScript of a page at hand, nothing has to be taken for granted of it (spec 001 FR11): no Rule of React, no step of this compiler, and not that React gives back what it has kept.
The components of the page are compiled, and then a check runs the page as it was beside the page as it is, with values that stand for many, and says whether both show the same in the engine of
each browser, whatever the visitor does and however often. That check is `Facts.Pages.agrees` of lean-web-facts, and its theorem is about the two texts.

Where it says no, blocks are given up until it says yes. Nobody trusts the search: what it gives back is a `Checked` page, and that has a proof in it. Where the check can't follow the page, as
when it asks a server for something, the page stays as it is.
-/

namespace ReactCompiler.Whole

open Facts (Source Pages)
open Facts.Syntax
open Std (HashMap HashSet)
open Code

/-! ## What comes out -/

/-- The page `src`, or one that can stand for it: in the engine of each browser, whatever the visitor does and however often, both show the same in the same order, and the model knows all that
they do. -/
structure Checked (W : Pages) (src : Source) where
  out : Source
  same : out = src ∨ W.Same src out

/-- The page as it was. -/
def Checked.itself (W : Pages) (src : Source) : Checked W src := ⟨src, .inl rfl⟩

/-- A page that waits for its visitor in the engine of each browser. This takes a while, so it's done once. -/
abbrev Loaded (W : Pages) (src : Source) := { ls : List Pages.Loaded // ls = W.loadAll src }

def load (W : Pages) (src : Source) : Loaded W src := ⟨W.loadAll src, rfl⟩

/-- Another page, when the check says yes to it. -/
def Loaded.ask {W : Pages} {src : Source} (l : Loaded W src) (out : Source) : Option (Checked W src) :=
  if h : Pages.agrees l.1 out = true then some ⟨out, .inr (Pages.agrees_sound (l.2 ▸ h))⟩ else none

/-! ## The functions of a page -/

/-- A component or a hook, and where it is. -/
structure Part where
  found : Found
  place : Place
  /-- How it can remember something, or why it can't. -/
  tools : Except String Memo.Tools

def Part.name (p : Part) : String := p.found.top.name.getD "a function without a name"

/-- The components and hooks of a page. -/
def partsOf (src : Source) : Except String (List Part) := do
  let tree ← (parseScript src).mapError reprStr
  let b := Bundle.of (← viewOf src tree)
  let tools : Memo.Tools := { cache := b.fresh "_c", changed := b.fresh "_changed" }
  return (located b.found (placesIn src.toArray tree).toList).map fun (f, place) => { found := f, place, tools := whoRemembers f.around.beside tools f.top }

/-- The expressions that the names stand for which the function had while it was compiled. -/
partial def backVisit (f : Found) (t : Memo.Tools) : Visit Id where
  expr e := match e with
    | .name x => (f.aliases[x]?).elim e (·.1)
    | .call (.name c) false [.expr (.num n)] => if c == t.cache then f.cache n.toUInt64.toNat else (backVisit f t).inExpr e
    | e => (backVisit f t).inExpr e
  stmt s := (backVisit f t).inStmt s
  stmts ss := ss.map (backVisit f t).stmt
  target e := (backVisit f t).inTarget e

/-- The text of the function, where it remembers only these blocks, and which ones it remembers. A function that remembers nothing stays as it is. -/
def Part.text (p : Part) (allowed : Nat → Bool) : Except String (Source × List Nat) := do
  let tools ← p.tools
  let w ← (compileFunction p.found.outside p.found.around.strict p.found.top (.ok tools) (allowed := allowed)).mapError Refusal.reasons
  if w.blocks.isEmpty then
    throw (match w.verdict with | .exact (some why) => why | _ => "it remembers nothing")
  let f := (backVisit p.found tools).func w.text
  -- A variable of its own must not hide what it uses from outside.
  let own := (resolve w.text p.found.top.isExpr).2.toList.map (·.2.original)
  let stands : StateM (HashSet String) Unit := p.found.aliases.toList.forM fun (_, e, _) => discard ((Scopes.namesVisit ()).expr e)
  let used := (stands.run (.ofList (tools.changed :: p.found.needs))).2
  if let some x := own.find? used.contains then throw s!"one of its variables hides a name that it needs: {x}"
  let text := if p.place.isDeclaration then print [.func f] else ((Print.expr (.func f) Print.ofAssign).run {}).2.units.toList
  return (text, w.blocks)

/-! ## A page with some blocks -/

/-- A block of a function, by their numbers. -/
abbrev Block := Nat × Nat

/-- The blocks that each function can remember by itself, or why it can't. -/
def blocksOf (parts : List Part) : List (Except String (List Nat)) := parts.map fun p => (p.text fun _ => true).map fun (_, bs) => bs.mergeSort

/-- The text of each function that remembers some of these blocks, and how many. -/
def textsWith (parts : List Part) (blocks : List Block) : List (Option (Source × Nat)) := parts.zipIdx.map fun (p, i) =>
  let mine := blocks.filterMap fun (j, b) => if j == i then some b else none
  if mine.isEmpty then none else (p.text mine.contains).toOption.map fun (t, bs) => (t, bs.length)

/-- The text with other texts in it, each from one place to another. -/
def splice (src : Source) (edits : List (Nat × Nat × Source)) : Source :=
  let text := src.toArray
  let edits := edits.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 ≤ b.2.1
  let (out, k) := edits.foldl (init := (([] : List Source), 0)) fun (out, k) (a, b, t) => (t :: (text.extract k a).toList :: out, b)
  ((text.extract k text.size).toList :: out).reverse.flatten

/-- The page in which these blocks are remembered. -/
def pageWith (src : Source) (parts : List Part) (blocks : List Block) : Source :=
  let texts := (parts.zip (textsWith parts blocks)).filterMap fun (p, t) => t.map fun (t, _) => (p, t)
  let ends := (texts.map fun (p, _) => p.place.inside).eraseDups
  let declaration := ((parts.findSome? fun p => p.tools.toOption).map fun t => print [t.declaration]).getD []
  splice src (texts.map (fun (p, t) => (p.place.start, p.place.stop, t)) ++ ends.map fun e => (e, e, Source.ofString "\n" ++ declaration ++ Source.ofString "\n"))

/-! ## The search -/

section
variable {W : Pages} {src : Source} {β : Type} {m : Type → Type} [Monad m] (ask : List β → m (Option (Checked W src)))

/-- As many of `more` as `ask` says yes to, beside those that the page remembers already: all of them, or some of the first half and then some of the second one. `tooMany` says whether the
answer for all of them is known to be no. -/
def largest : (fuel : Nat) → (page : List β × Checked W src) → (more : List β) → (tooMany : Bool) → m (List β × Checked W src)
  | 0, page, _, _ | _, page, [], _ => pure page
  | n + 1, page, more, tooMany => do
    let all := page.1 ++ more
    let answer ← if tooMany then pure none else ask all
    match answer with
    | some c => return (all, c)
    | none =>
      if more.length == 1 then return page
      let (one, two) := more.splitAt (more.length / 2)
      let first ← largest n page one false
      largest n first two (first.1.length == page.1.length + one.length)

end

/-- What the search says on its way. -/
inductive Event where
  | asks (blocks : List Block) (bytes : Nat)
  | hears (isSame : Bool)
  /-- The check doesn't even say that the page is the same as itself. -/
  | isUnknown

/-- What came of a page. -/
structure Outcome (W : Pages) (src : Source) where
  page : Checked W src
  /-- Each component and hook: how many blocks it remembers, and how many it could, or why it remembers nothing. -/
  functions : List (String × Except String (Nat × Nat))

/-- spec 001 FR11: the page with its components and hooks compiled, as far as the check says that it shows the same. It asks `most` times. -/
def compileWith {m : Type → Type} [Monad m] (say : Event → m Unit) (W : Pages) (src : Source) (most : Nat) : m (Outcome W src) := do
  let .ok parts := partsOf src | return { page := .itself W src, functions := [] }
  let each := blocksOf parts
  let all : List Block := each.zipIdx.flatMap fun (bs, i) => (bs.toOption.getD []).map (i, ·)
  let outcome (kept : List Block) (page : Checked W src) : Outcome W src :=
    { page, functions := (parts.zip (each.zip (textsWith parts kept))).map fun (p, bs, t) => (p.name, bs.map fun bs => ((t.map (·.2)).getD 0, bs.length)) }
  if all.isEmpty then return outcome [] (.itself W src)
  let loaded := load W src
  let ask (blocks : List Block) : StateT Nat m (Option (Checked W src)) := do
    if (← get) ≥ most then return none
    let out := pageWith src parts blocks
    say (.asks blocks out.length)
    let answer := loaded.ask out
    modify (· + 1)
    say (.hears answer.isSome)
    return answer
  let search : StateT Nat m (List Block × Checked W src) := do
    if let some c ← ask all then return (all, c)
    if (loaded.ask src).isNone then
      say .isUnknown
      return ([], .itself W src)
    largest ask (2 * all.length) ([], .itself W src) all true
  let ((kept, page), _) ← search.run 0
  return outcome kept page

/-- The same without a word. -/
def compile (W : Pages) (src : Source) (most : Nat := 1000) : Source := (compileWith (m := Id) (fun _ => ()) W src most).page.out

/-- spec 001 FR11: what the compiler makes of a page is that page, or can stand for it. This is so for every text, and takes nothing for granted of it. -/
theorem compile_same (W : Pages) (src : Source) (most : Nat) : compile W src most = src ∨ W.Same src (compile W src most) := (compileWith (m := Id) (fun _ => ()) W src most).page.same

/-- So both do the same, whatever that is: in the engine of each browser, whatever the visitor does and however often, one ends and shows something exactly when the other one does, and one runs for
ever exactly when the other one does. -/
theorem compile_behaves (W : Pages) (src : Source) (most : Nat) (p : EcmaEngine.Profile) (hp : p ∈ Facts.Page.browsers) :
    (W.watch p hp).page.SameBehavior ((W.watch p hp).page.start src) ((W.watch p hp).page.start (compile W src most)) := by
  rcases compile_same W src most with h | h
  · rw [h]; exact .refl _
  · exact (h p hp).same

/-- On the page with a button. -/
theorem compile_button (src : Source) (most : Nat) : compile Facts.Click.pages src most = src ∨ Facts.Click.Same src (compile Facts.Click.pages src most) := compile_same _ src most

/-- On the page on lean-web's DOM. -/
theorem compile_dom (src : Source) (most : Nat) : compile Facts.Dom.pages src most = src ∨ Facts.Dom.Same src (compile Facts.Dom.pages src most) := compile_same _ src most

end ReactCompiler.Whole
