import ReactCompiler.Flow.Draw
import ReactCompiler.Rules

/-!
# What is so from some place on

The guide of the check says of a variable what it can have in the whole function. Some things are so only from a place on: when an object went to a hook or into JSX, nobody changes it any more, so
a call after that may have it. This goes along the function with a list of such facts, and sees for each step that they still hold. `Table` says which ones hold where ways come together. It can
come from anybody.

The variables are those of the chart of a tree, where 0 is the value that is there.
-/

namespace ReactCompiler.Blocks

open Tree Rules

/-- What is known of some variables. -/
inductive Fact where
  /-- React has got all objects in this one that the render has made. -/
  | given (x : Nat)
  /-- The two have the same value. -/
  | same (x y : Nat)
  /-- From the value of the first one one gets to all objects in the second one: it's a function that captured it. -/
  | inside (x y : Nat)
deriving DecidableEq, Repr

namespace Fact

def speaksOf (z : Nat) : Fact → Bool
  | .given x => x == z
  | .same x y | .inside x y => x == z || y == z

/-- What is so of `z`, too, when it gets the value of `y`. `stays` says which variables aren't written. -/
def also (stays : Nat → Bool) (y z : Nat) : Fact → List Fact
  | .given x => if x = y then [.given z] else []
  | .same u v => (if u = y ∧ stays v = true then [.same z v] else []) ++ if v = y ∧ stays u = true then [.same z u] else []
  | .inside u v => (if u = y ∧ stays v = true then [.inside z v] else []) ++ if v = y ∧ stays u = true then [.inside u z] else []

/-- The variables whose objects one gets to from the value of `a`. -/
def from_ (a : Nat) : Fact → List Nat
  | .given _ => []
  | .same u v => (if u = a then [v] else []) ++ if v = a then [u] else []
  | .inside u v => if u = a then [v] else []

end Fact

/-- After these variables have got their values, all at once. -/
def moved (moves : List (Nat × Chart.Source)) (fs : List Fact) : List Fact :=
  let stays (x : Nat) : Bool := (moves.lookup x).isNone
  fs.filter (fun f => moves.all fun m => !f.speaksOf m.1) ++ moves.flatMap fun (z, s) => match s with
    | .var y => if moves.lookup z = some s then (if stays y then [.same z y] else []) ++ fs.flatMap (·.also stays y z) else []
    | _ => []

/-- An instruction that changes nothing that was there. -/
def isQuiet : Role → Bool
  | .reads | .computes | .tells | .makes | .closes | .captures | .shows => true
  | .calls | .converts | .hook | .lends => false

/-- React gets what it reaches. -/
def frees : Role → Bool
  | .shows | .hook | .lends => true
  | _ => false

/-- What stays so when an instruction with this role has ended and these variables are written. -/
def kept (role : Role) (written : List Nat) (fs : List Fact) : List Fact := fs.filter fun f => written.all (fun z => !f.speaksOf z) && match f with
  | .inside _ _ => isQuiet role
  | _ => true

/-- After an instruction has ended with a value. -/
def ran (role : Role) (args : List Nat) (result : Nat) (targets : List Nat) (fs : List Fact) : List Fact :=
  let reached := (args ++ args.flatMap fun a => fs.flatMap (·.from_ a)).filter fun z => !(result :: targets).contains z
  kept role (result :: targets) fs ++ (if frees role then reached.map .given else []) ++
    if (role = .closes ∨ role = .captures) ∧ targets = [] then reached.map (.inside result) else []

section
variable {Op Ask : Type}

/-- The variables that an action reads of which it says that React has got what is in them. -/
def saysGiven : Action Op → List Place
  | .load x | .store _ _ x => [x].filter (·.given)
  | .declare _ _ => []
  | .op _ args _ _ => args.filter (·.given)

/-- What an action says is known. -/
def knownAt (fs : List Fact) : Point Op Ask → Bool
  | ⟨.value (.action a), _⟩ => (saysGiven a).all fun x => fs.contains (.given (key x))
  | _ => true

/-- What holds where ways come together. -/
structure Table (Op Ask : Type) where
  entries : Array (Point Op Ask × List Fact) := #[]
  /-- The entries that can be for this point. -/
  find : Point Op Ask → List Nat := fun _ => []
  /-- After how many steps to give up. Without loops it's enough when that's as many as there are in the function. -/
  fuel : Nat := 1000

variable [DecidableEq Op] [DecidableEq Ask] (role : Action Op → Role) (T : Table Op Ask)

/-- What holds at a point, if it has an entry. -/
def Table.facts (p : Point Op Ask) : Option (List Fact) := (T.find p).findSome? fun i => (T.entries[i]?).bind fun (q, fs) => if p = q then some fs else none

omit [DecidableEq Op] [DecidableEq Ask] in
/-- Where it goes on, with what is known there. -/
def onward (role : Role) (fs : List Fact) : Chart.Act Op Ask (Point Op Ask) → List (Point Op Ask × List Fact)
  | .stops | .returns _ | .throws _ => []
  | .goes e => [(e.to, moved e.moves fs)]
  | .asks _ _ yes no => [(yes.to, moved yes.moves fs), (no.to, moved no.moves fs)]
  | .picks _ _ arms otherwise => arms.map (fun a => (a.2.to, moved a.2.moves fs)) ++ [(otherwise.to, moved otherwise.moves fs)]
  | .runs _ args x xs after caught => (after, ran role args x xs fs) :: match caught with
    | some (y, e) => [(e.to, moved e.moves (kept role y.toList fs))]
    | none => []

/-- Goes on from some points to the next entries, on all ways, one after the other. An entry doesn't arrive at itself: the Boolean says whether there was a step. -/
def follow : Nat → List (Bool × Point Op Ask × List Fact) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, (hasMoved, p, fs) :: todo => match if hasMoved then T.facts p else none with
    | some gs => gs.all fs.contains && follow n todo
    | none => knownAt fs p && follow n ((onward (p.role role) fs p.act).map (fun q => (true, q.1, q.2)) ++ todo)

/-- All that the function says is known is so. -/
def saysRight (f : Function Op Ask) : Bool := follow role T T.fuel [(true, ⟨.stmts f.body, []⟩, [])] && T.entries.all fun (p, fs) => follow role T T.fuel [(false, p, fs)]

/-! ## What that comes to -/

/-- At this point one of the lists is right, and these facts have all that is in it. -/
def Onward (S : Point Op Ask → List Fact → Prop) (p : Point Op Ask) (fs : List Fact) : Prop := ∃ gs, (∀ g ∈ gs, g ∈ fs) ∧ S p gs

/-- Wherever it goes on, it does with the facts that hold there. -/
def NextOK (S : Point Op Ask → List Fact → Prop) (role : Role) (fs : List Fact) : Chart.Act Op Ask (Point Op Ask) → Prop
  | .stops | .returns _ | .throws _ => True
  | .goes e => Onward S e.to (moved e.moves fs)
  | .asks _ _ yes no => Onward S yes.to (moved yes.moves fs) ∧ Onward S no.to (moved no.moves fs)
  | .picks _ _ arms otherwise => (∀ a ∈ arms, Onward S a.2.to (moved a.2.moves fs)) ∧ Onward S otherwise.to (moved otherwise.moves fs)
  | .runs _ args x xs after caught => Onward S after (ran role args x xs fs) ∧ ∀ y e, caught = some (y, e) → Onward S e.to (moved e.moves (kept role y.toList fs))

/-- `S` has for each point that a function comes to facts that hold there, and with these it goes on. -/
structure Follows (role : Action Op → Role) (f : Function Op Ask) (S : Point Op Ask → List Fact → Prop) : Prop where
  start : Onward S ⟨.stmts f.body, []⟩ []
  known : ∀ {p fs}, S p fs → knownAt fs p = true
  next : ∀ {p fs}, S p fs → NextOK S (p.role role) fs p.act

/-- What comes later is done, too. -/
theorem follow_rest {role : Action Op → Role} {T : Table Op Ask} {todo : List (Bool × Point Op Ask × List Fact)} :
    ∀ {n : Nat} {xs : List (Bool × Point Op Ask × List Fact)}, follow role T n (xs ++ todo) = true → ∃ m, follow role T m todo = true
  | n, [], h => ⟨n, h⟩
  | 0, _ :: _, h => by cases h
  | n + 1, (b, p, fs) :: xs, h => by
    rw [List.cons_append, follow] at h
    split at h
    · exact follow_rest (Bool.and_eq_true_iff.1 h).2
    · rw [← List.append_assoc] at h; exact follow_rest (Bool.and_eq_true_iff.1 h).2

theorem saysRight_follows {role : Action Op → Role} {T : Table Op Ask} {f : Function Op Ask} (h : saysRight role T f = true) :
    Follows role f fun p fs => ∃ n todo, follow role T n ((false, p, fs) :: todo) = true := by
  simp only [saysRight, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  have arrives {n p fs todo} (hf : follow role T n ((true, p, fs) :: todo) = true) : Onward (fun p fs => ∃ n todo, follow role T n ((false, p, fs) :: todo) = true) p fs := by
    cases n with
    | zero => cases hf
    | succ n =>
      rw [follow] at hf
      split at hf
      · next gs hg =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hf
        obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some (show T.facts p = some gs from hg)
        obtain ⟨⟨q, gs'⟩, hj, hq⟩ := Option.bind_eq_some_iff.1 hi
        by_cases he : p = q
        · subst he
          simp only [ite_true, Option.some.injEq] at hq
          subst hq
          exact ⟨gs', hf.1, _, _, h.2 (p, gs') (Array.mem_of_getElem? hj)⟩
        · simp only [he, ite_false, reduceCtorEq] at hq
      · refine ⟨fs, fun _ h => h, n + 1, todo, ?_⟩
        rw [follow]
        simpa using hf
  have goes {p fs} (hp : ∃ n todo, follow role T n ((false, p, fs) :: todo) = true) :
      knownAt fs p = true ∧ ∀ q ∈ onward (p.role role) fs p.act, Onward (fun p fs => ∃ n todo, follow role T n ((false, p, fs) :: todo) = true) q.1 q.2 := by
    obtain ⟨n, todo, hp⟩ := hp
    cases n with
    | zero => cases hp
    | succ n =>
      rw [follow] at hp
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hp
      refine ⟨hp.1, fun q hq => ?_⟩
      obtain ⟨xs, ys, e⟩ := List.append_of_mem hq
      have hf := hp.2
      rw [e, List.map_append, List.append_assoc] at hf
      obtain ⟨m, hm⟩ := follow_rest hf
      exact arrives hm
  refine ⟨arrives h.1, fun hp => (goes hp).1, fun {p fs} hp => ?_⟩
  have hn := (goes hp).2
  cases ha : p.act <;> rw [ha] at hn <;> simp only [NextOK, onward] at hn ⊢
  · exact hn _ List.mem_cons_self
  · exact ⟨hn _ List.mem_cons_self, hn _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact ⟨fun a ha => hn _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)), hn _ (List.mem_append_right _ List.mem_cons_self)⟩
  · refine ⟨hn _ List.mem_cons_self, fun y e he => ?_⟩
    subst he
    exact hn _ (List.mem_cons_of_mem _ List.mem_cons_self)

end

end ReactCompiler.Blocks
