import ReactCompiler.Validate.Analysis

/-!
# validateNoRefAccessInRender

React doesn't render again when a ref changes, so a component doesn't look at one while it renders, and doesn't write one (`ValidateNoRefAccessInRender.ts`). A function that does may be made, and
may be given to an effect or to an element, but isn't called then. One thing is allowed: `if (ref.current == null) { ref.current = …; }` gives a ref its first value.
-/

namespace ReactCompiler.Validate

open Std (TreeMap)
open Choose

/-- What a value has to do with refs. Refs are numbers. -/
inductive Access where
  | none
  /-- `null` or `undefined`. -/
  | nothing
  /-- Whether the ref is empty. -/
  | guard (ref : Nat)
  | ref (ref : Nat)
  /-- What is in a ref, with the place where it was read. -/
  | content (loc : Option Loc) (ref : Option Nat)
  /-- An object or a function: what is in it, and for a function whether a call reads a ref, and what it gives. -/
  | part (content : Option Access) (fn : Option (Bool × Access))
deriving Repr, Inhabited

partial def Access.same : Access → Access → Bool
  | .none, .none | .nothing, .nothing | .ref _, .ref _ => true
  | .guard r, .guard s => r == s
  | .content l _, .content m _ => l == m
  | .part c f, .part d g =>
    (match f, g with
      | .none, .none => true
      | some (a, x), some (b, y) => a == b && x.same y
      | _, _ => false) &&
    match c, d with
      | .none, .none => true
      | some x, some y => x.same y
      | _, _ => false
  | _, _ => false

/-- What is in it, however deep. -/
partial def Access.inside : Access → Access
  | .part (some a) _ => a.inside
  | a => a

structure Refs where
  /-- Whether something new is known of a variable. -/
  changed : Bool := false
  of : TreeMap Nat Access := {}
  /-- The variable of which one is a copy or a part. -/
  origin : TreeMap Nat Nat := {}
  /-- A number that no ref has. -/
  next : Nat := 0

abbrev RefM := StateT Refs (Except Refusal)

namespace Refs

def fresh : RefM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

mutual

partial def join (a b : Access) : RefM Access := match a, b with
  | .none, b => return b
  | a, .none => return a
  | .guard r, .guard s => return if r = s then a else .none
  | .guard _, .nothing | .nothing, .guard _ => return .none
  | .guard _, b | .nothing, b => return b
  | _, .guard _ => return b
  | a, .nothing => return a
  | a, b => joinParts a b

partial def joinParts (a b : Access) : RefM Access := match a, b with
  | .content _ r, .content _ s => return if r = s then a else .content .none .none
  | .content .., _ => return .content .none .none
  | _, .content .. => return b
  | .ref r, .ref s => if r = s then return a else return .ref (← fresh)
  | .ref _, _ | _, .ref _ => return .ref (← fresh)
  | .part c f, .part d g => do
    let fn ← match f, g with
      | .none, g => pure g
      | f, .none => pure f
      | some (x, r), some (y, s) => do pure (some (x || y, ← join r s))
    let content ← match c, d with
      | .none, d => pure d
      | c, .none => pure c
      | some c, some d => do pure (some (← joinParts c d))
    return .part content fn
  | a, _ => return a

end

def joinAll (as : List Access) : RefM Access := as.foldlM join .none

def at? (x : Place) : RefM (Option Access) := return let s := (← getThe Refs); s.of[s.origin.getD x.id x.id]?

def get (x : Place) : RefM Access := return (← at? x).getD .none

def set (x : Place) (a : Access) : RefM Unit := do
  let s ← getThe Refs
  let x := s.origin.getD x.id x.id
  let old := s.of[x]?
  let new ← join a (old.getD .none)
  let isNew := match old with
    | .none => !(new matches .none)
    | some old => !old.same new
  modifyThe Refs fun s => { s with changed := s.changed || isNew, of := s.of.insert x new }

end Refs

/-! ## Messages -/

def accessesRef (notes : List (Option Loc × String)) : Complaint where
  category := .refs
  reason := "Cannot access refs during render"
  description := some ("React refs are values that are not needed for rendering. Refs should only be accessed outside of render, such as in event handlers or effects. Accessing a ref value (the " ++
    "`current` property) during render can cause your component not to update as expected (https://react.dev/reference/react/useRef)")
  notes

def readsRef (loc : Loc) : Complaint := accessesRef [(some loc, "Cannot access ref value during render")]

open Refs

/-- The value isn't what is in a ref. -/
def notContent (x : Place) : RefM (List Complaint) := return match (← get x).inside with
  | .content loc _ => [readsRef (loc.getD x.loc)]
  | _ => []

/-- And it's no function that reads one. -/
def notReading (x : Place) : RefM (List Complaint) := return match (← get x).inside with
  | .content loc _ => [readsRef (loc.getD x.loc)]
  | .part _ (some (true, _)) => [readsRef x.loc]
  | _ => []

/-- And no ref either: somebody gets it who can read it now. -/
def notGiven (x : Place) : RefM (List Complaint) := do
  let said (loc : Loc) : List Complaint := [accessesRef [(some loc, "Passing a ref to a function may read its value during render")]]
  return match (← get x).inside with
    | .content loc _ => said (loc.getD x.loc)
    | .ref _ | .part _ (some (true, _)) => said x.loc
    | _ => []

def notWritten (x : Place) (loc : Loc) : RefM (List Complaint) := do
  let said (loc : Loc) : List Complaint := [accessesRef [(some loc, "Cannot update ref during render")]]
  return match (← get x).inside with
    | .content l _ => said (l.getD loc)
    | .ref _ => said loc
    | _ => []

/-- Whether a ref is empty is only for an `if`. -/
def notGuard (x : Place) : RefM (List Complaint) := return if (← get x) matches .guard _ then [readsRef x.loc] else []

/-! ## The function -/

section
variable {Op Ask : Type} (A : Analysis Op Ask)

/-- The copies and parts of other variables. What is in a ref isn't a part of it here. -/
def origins (f : Graph.Function Op Ask) : TreeMap Nat Nat := f.blocks.foldl (init := {}) fun m b => b.instrs.foldl (init := m) fun m i =>
  let of (x : Place) := m.getD x.id x.id
  match A.look i with
  | .load x => m.insert i.lvalue.id (of x)
  | .store _ x y => (m.insert i.lvalue.id (of y)).insert x.id (of y)
  | .loadProperty x p => if A.types.isRef x && p == .name "current" then m else m.insert i.lvalue.id (of x)
  | _ => m

/-- What is known from its type. -/
def typed (x : Place) : RefM Access := do
  if A.types.isRefValue x then return .content .none .none
  if A.types.isRef x then return .ref (← fresh)
  return .none

/-- What a call does wrong with its arguments. `inJsx` are the variables that an element shows, and `effects` what the call does with its values. -/
def callAccess (inJsx : Nat → Bool) (effects : List Fx) (callee : Place) (i : Graph.Instr Op) : RefM (List Complaint) := do
  let all (check : Place → RefM (List Complaint)) : RefM (List Complaint) := return (← (A.reads i).mapM check).flatten
  let hook := A.types.hook? callee
  if A.types.isRef i.lvalue || hook.any fun h => h != "useState" && h != "useReducer" then all notContent
  else if inJsx i.lvalue.id then all notReading
  else if hook.isSome then all notGiven
  else
    let mut seen : List (Nat × Bool) := []
    let mut out := []
    for e in effects do
      let some (x, strict) := (match e with
        | .freeze x _ _ => some (x, false)
        | .mutate _ _ x _ | .render x | .capture x _ | .alias x _ | .maybeAlias x _ | .assign x _ | .createFrom x _ => some (x, true)
        -- a function that is known to freeze it keeps it for later
        | .immutableCapture x _ => some (x, !effects.any fun | .freeze y _ _ => y.id = x.id | _ => false)
        | _ => none) | continue
      if seen.contains (x.id, strict) then continue
      seen := (x.id, strict) :: seen
      out := out ++ (← if strict then notGiven x else notContent x)
    return out

/-- What an instruction does wrong, and what is known of its values then. `empty` are the refs that are known to be empty, each with the block where that ends. -/
partial def instrAccess (f : Graph.Function Op Ask → Doings → RefM (List Complaint × Access)) (inJsx : Nat → Bool) (doings : Doings) (empty : List (Nat × Nat)) (i : Graph.Instr Op) :
    RefM (List Complaint × List (Nat × Nat)) := do
  let to := i.lvalue
  let all (check : Place → RefM (List Complaint)) : RefM (List Complaint) := return (← (A.reads i).mapM check).flatten
  let copy (x y : Place) : RefM Unit := do set y ((← at? x).getD (← typed A y))
  let element (x : Place) : RefM (Option Access) := return match ← get x with
    | .part c _ => c
    | .ref r => some (.content (some i.loc) (some r))
    | _ => none
  let object (known : List Access) : RefM (List Complaint) := do
    let out ← all notContent
    let content ← joinAll (known ++ (← (A.reads i).mapM get))
    set to (match content with
      | .none | .guard _ | .nothing => .none
      | c => .part (some c) none)
    return out
  let store (x y : Place) : RefM Unit := do
    if let t@(.part ..) := ← get y then set x (← match ← at? x with
      | some old => join t old
      | none => pure t)
  let mut out : List Complaint := []
  let mut empty := empty
  match A.look i with
  | .jsx .. | .jsxFragment .. => out ← all notContent
  | .loadElement x k | .loadForUpdate x k _ =>
    out ← notContent k
    set to ((← element x).getD (← typed A to))
  | .loadProperty x _ => set to ((← element x).getD (← typed A to))
  | .typeCast x | .loadContext x | .load x => copy x to
  | .storeContext _ x y | .store _ x y =>
    copy y x
    copy y to
  | .pattern _ _ parts x =>
    let inside := match ← get x with
      | .part c _ => c
      | _ => none
    for y in to :: parts.map Part.place do set y (inside.getD (← typed A y))
  | .function g | .objectMethod g =>
    let some g := A.inners[g]? | return ([], empty)
    let (wrong, gives) ← f g.graph g.doings
    set to (.part none (some (if wrong.isEmpty then (false, gives) else (true, .none))))
  | .call g _ | .callMethod _ g _ | .new g _ =>
    let known := match ← get g with
      | .part _ fn => fn
      | _ => none
    if known.any Prod.fst then out := [accessesRef [(some g.loc, "This function accesses a ref value")]]
    else out ← callAccess A inJsx (doings.get i) g i
    set to ((known.map Prod.snd).getD .none)
  | .object .. | .array _ => out ← object []
  | .extend x _ _ => out ← object (match ← get x with | .part c _ => c.toList | _ => [])
  | .deleteProperty x _ => out ← notWritten x i.loc
  | .deleteElement x k => out := (← notWritten x i.loc) ++ (← notReading k)
  | .storeProperty x _ y =>
    -- a ref that is known to be empty gets its first value, once
    let first := match ← get x with
      | .ref r => empty.find? (·.2 = r)
      | _ => none
    match first with
    | some e => empty := empty.filter (· != e)
    | none => out ← notWritten x i.loc
    out := out ++ (← notContent y)
    store x y
  | .storeElement x k y =>
    out := (← notWritten x i.loc) ++ (← notReading k) ++ (← notContent y)
    store x y
  | .startMemoize .. | .finishMemoize .. => pure ()
  | .loadGlobal b => if b.name = "undefined" then set to .nothing
  | .primitive _ isNothing => if isNothing then set to .nothing
  | .unary "!" x =>
    match ← get x with
    | .content _ (some r) =>
      set to (.guard r)
      out := [accessesRef [(some x.loc, "Cannot access ref value during render"),
        (none, "To initialize a ref only once, check that the ref is null with the pattern `if (ref.current == null) { ref.current = ... }`")]]
    | _ => out ← notReading x
  | .binary _ x y =>
    let (a, b) := (← get x, ← get y)
    let ref := match a, b with
      | .content _ (some r), _ | _, .content _ (some r) => some r
      | _, _ => none
    match ref, a matches .nothing || b matches .nothing with
    | some r, true => set to (.guard r)
    -- it calls no function
    | _, _ => out ← all notContent
  | _ => out ← all notReading
  out := out ++ (← all notGuard)
  if A.types.isRef to && !((← get to) matches .ref _) then set to (← join (← get to) (.ref (← fresh)))
  if A.types.isRefValue to && !((← get to) matches .content ..) then set to (← join (← get to) (.content (some i.loc) none))
  return (out, empty)

/-- What a function does wrong when it's called, and what it gives. -/
partial def refAccess (f : Graph.Function Op Ask) (doings : Doings) : RefM (List Complaint × Access) := do
  for p in f.params do set p.place (← typed A p.place)
  let shown : Std.TreeSet Nat := .ofList (f.blocks.flatMap fun b => b.instrs.flatMap fun i => match A.look i with
    | .jsx _ _ _ children _ | .jsxFragment children _ => children.map Place.id
    | _ => [])
  let mut gives : List Access := []
  for round in [0:10] do
    if round != 0 && !(← getThe Refs).changed then break
    modifyThe Refs ({ · with changed := false })
    gives := []
    let mut out : List Complaint := []
    let mut empty : List (Nat × Nat) := []
    for b in f.blocks do
      empty := empty.filter (·.1 != b.id)
      for φ in b.phis do set φ.place (← joinAll (← φ.operands.mapM fun (_, x) => get x))
      for i in b.instrs do
        let (more, rest) ← instrAccess A refAccess shown.contains doings empty i
        out := out ++ more
        empty := rest
      if let .if _ x _ _ next := b.last then
        if let .guard r := ← get x then
          if !empty.any (·.2 = r) then empty := empty ++ [(next, r)]
      for x in b.last.variables do
        if b.last matches .return .. then
          out := out ++ (← notContent x) ++ (← notGuard x)
          gives := gives ++ (← at? x).toList
        else
          out := out ++ (← notReading x)
          if !(b.last matches .if ..) then out := out ++ (← notGuard x)
    if !out.isEmpty then return (out, .none)
  if (← getThe Refs).changed then throw (Refusal.broken "Ref type environment did not converge")
  return ([], ← joinAll gives)

end

def validateNoRefAccessInRender {Op Ask : Type} (A : Analysis Op Ask) (f : Graph.Function Op Ask) (doings : Doings) : Except Refusal (List Complaint) := do
  let ((out, _), _) ← (refAccess A f doings).run { origin := origins A f }
  return out

end ReactCompiler.Validate
