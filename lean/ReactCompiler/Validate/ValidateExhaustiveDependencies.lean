import ReactCompiler.Validate.Analysis

/-!
# validateExhaustiveDependencies

The array that `useMemo`, `useCallback` or `useEffect` gets has everything in it that the function uses and that can be another value next time, and nothing else
(`ValidateExhaustiveDependencies.ts`). The compiler finds out itself what a value depends on. So with other dependencies in the source a function would run more often, or less often, than it did.
-/

namespace ReactCompiler.Validate

open Std (TreeMap TreeSet)
open Choose

/-- Something that a function uses. -/
inductive Used where
  /-- A variable of the component, or a part of it. -/
  | variable (x : Place) (path : List PathStep) (loc : Loc)
  /-- A variable that is declared outside, by its name. -/
  | outside (name : String)
deriving Repr, Inhabited

/-- What the value of a variable is. -/
inductive Origin where
  | one (u : Used)
  /-- A function or an array: all that it uses, and where an array is. -/
  | all (us : List Used) (loc : Option Loc := none)
deriving Repr, Inhabited

def Origin.uses : Origin → List Used
  | .one u => [u]
  | .all us _ => us

/-! ## Comparing them -/

def samePath (isStrict : Bool) (p q : List PathStep) : Bool := p.length == q.length && (p.zip q).all fun (a, b) => a.property == b.property && (!isStrict || a.optional == b.optional)

/-- The one is a part of the way to the other. -/
def isOnPath (isStrict : Bool) (p q : List PathStep) : Bool := p.length ≤ q.length && samePath isStrict p (q.take p.length)

def pathText (path : List PathStep) : String := String.join (path.map fun p => (if p.optional then "?." else ".") ++ match p.property with | .name n => n | .index n => toString n)

/-- As `localeCompare` has it for names: letters without regard to their case, after all that is no letter, and a small letter before the same large one. -/
def compareNames (a b : String) : Ordering :=
  let key (c : Char) : Nat := if c == '_' then 0 else if c == '$' then 1 else if c.isDigit then 2 + c.toNat else if c.isAlpha then 1000 + c.toLower.toNat else 10000 + c.toNat
  let keys (s : String) : List Nat := s.toList.map key
  (compare (keys a) (keys b)).then (compare (b.toList.map Char.toNat) (a.toList.map Char.toNat))

section
variable {Op Ask : Type} (A : Analysis Op Ask)

def Used.name : Used → String
  | .variable x .. => (A.context.name x.decl).getD ""
  | .outside n => n

def Used.text (u : Used) : String := u.name A ++ match u with
  | .variable _ p _ => pathText p
  | .outside _ => ""

/-- By name, and the shorter ones first. -/
def Used.compare (u v : Used) : Ordering := match u, v with
  | .variable x p _, .variable y q _ =>
    if x.id != y.id then compareNames (u.name A) (v.name A)
    else (Ord.compare p.length q.length).then (((p.zip q).findSome? fun (a, b) =>
      if a.optional != b.optional then some (if a.optional then .lt else .gt)
      else if a.property != b.property then some (compareNames (pathText [a]) (pathText [b])) else none).getD .eq)
  | _, _ => compareNames (u.name A) (v.name A)

/-- Who depends on `u` depends on `v`, too. -/
def Used.covers : Used → Used → Bool
  | .variable x p _, .variable y q _ => x.id == y.id && isOnPath true p q
  | .outside m, .outside n => m == n
  | _, _ => false

def Used.isEvent : Used → Bool
  | .variable x .. => A.types.isFunction x "BuiltInEffectEventFunction"
  | .outside _ => false

/-- It may be among the dependencies, and doesn't have to. -/
def Used.isOptional (reactive : Nat → Bool) : Used → Bool
  | .variable x .. => !reactive x.id && (A.types.isStable x || A.types.isPrimitive x)
  | .outside _ => false

def givenText (d : Given) : String := (match d.root with | .inl x => (A.context.name x.decl).getD "" | .inr n => n) ++ pathText d.path

/-- What is wrong with the dependencies that somebody has given, when `all` is what the function uses. `loc` is where they are. -/
def wrongDependencies (reactive : Nat → Bool) (category : Category) (report : Report) (all : List Used) (wanted : List Given) (loc : Option Loc) : Option Complaint :=
  let sorted := all.mergeSort fun u v => u.compare A v != .gt
  let needed := sorted.foldl (fun us u => if us.any (·.covers u) then us else us ++ [u]) []
  let isMatch (u : Used) (d : Given) : Bool := match u, d.root with
    | .variable x p _, .inl y => x.id == y.id && (samePath true d.path p || isOnPath false d.path p)
    | .outside m, .inr n => m == n
    | _, _ => false
  let isInside (u : Used) : Bool := u matches .variable ..
  let missing := if report == .extra then [] else needed.filter fun u => isInside u && !u.isEvent A && !wanted.any (isMatch u) && !u.isOptional A reactive
  let outside := (needed.filter (!isInside ·)).flatMap fun u => wanted.filter (isMatch u)
  let extra := if report == .missing then [] else
    outside ++ wanted.filter fun d => !(d.root.isLeft && d.isConstant) && !needed.any fun u => !u.isEvent A && isMatch u d
  if missing.isEmpty && extra.isEmpty then none else
    let both (a b : String) (between : String) : String := between.intercalate ((if missing.isEmpty then [] else [a]) ++ if extra.isEmpty then [] else [b])
    let isMemo := category == .memoDependencies
    let missingNotes := missing.filterMap fun
      | u@(.variable x _ l) => some (some l, s!"Missing dependency `{u.text A}`" ++ if A.types.isStable x then ". Refs, setState functions, and other \"stable\" values generally do not need to " ++
          "be added as dependencies, but this variable may change over time to point to different values" else "")
      | _ => none
    let extraNotes := extra.map fun d =>
      let text := givenText A d
      (some d.loc, match d.root with
        | .inr _ => s!"Unnecessary dependency `{text}`. Values declared outside of a component/hook should not be listed as dependencies as the component will not re-render if they change"
        | .inl x =>
          let covers (u : Used) : Bool := match u with
            | .variable y p _ => x.id == y.id && isOnPath false p d.path
            | .outside _ => false
          match needed.find? covers with
          | some u =>
            if u.isEvent A then s!"Functions returned from `useEffectEvent` must not be included in the dependency array. Remove `{text}` from the dependencies."
            else if u.isOptional A reactive then s!"Unnecessary dependency `{text}`"
            else s!"Overly precise dependency `{text}`, use `{u.text A}` instead"
          | none => s!"Unnecessary dependency `{text}`")
    let right := needed.filter fun u => isInside u && !u.isOptional A reactive && !u.isEvent A
    some {
      category
      reason := s!"Found {both "missing" "extra" "/"} {if isMemo then "memoization" else "effect"} dependencies"
      description := some (if isMemo then both "Missing dependencies can cause a value to update less often than it should, resulting in stale UI"
          "Extra dependencies can cause a value to update more often than it should, resulting in performance problems such as excessive renders or effects firing too often" ". "
        else both "Missing dependencies can cause an effect to fire less often than it should"
          "Extra dependencies can cause an effect to fire more often than it should, resulting in performance problems such as excessive renders and side effects" ". ")
      notes := missingNotes ++ extraNotes ++ loc.toList.map fun _ => (none, s!"Inferred dependencies: `[{", ".intercalate (right.map (·.text A))}]`") }

/-! ## What a function uses -/

/-- The variables that a chain such as `a?.b.c` goes on from, each with whether there is a question mark. -/
def optionalPlaces (f : Graph.Function Op Ask) : TreeMap Nat Bool :=
  let (_, out) := f.blocks.foldl (init := (({} : TreeSet Nat), ({} : TreeMap Nat Bool))) fun (seen, out) b => match b.last with
    | .optional o test next => if seen.contains b.id then (seen, out) else go (f.blocks.length + 1) next [some o] test (seen.insert b.id, out)
    | _ => (seen, out)
  out
where
  /-- `waiting` has one entry for each test that is still to come, the next one first. -/
  go : Nat → Nat → List (Option Bool) → Nat → TreeSet Nat × TreeMap Nat Bool → TreeSet Nat × TreeMap Nat Bool
    | 0, _, _, _, s => s
    | n + 1, last, waiting, b, (seen, out) =>
      let seen := seen.insert b
      match (f.block? b).map Graph.Block.last with
      | some (.branch _ x yes _ next) =>
        let note (out : TreeMap Nat Bool) (x : Place) := match waiting with
          | some o :: _ => out.insert x.id o
          | _ => out
        let out := note out x
        if next != last then go n last waiting.tail next (seen, out)
        else (seen, match ((f.block? yes).bind fun b => b.instrs.getLast?).map Graph.Instr.action with
          | some (.store _ _ y) => note out y
          | _ => out)
      | some (.optional o test _) => go n last (some o :: waiting) test (seen, out)
      | some (.logical test _) | some (.ternary test _) => go n last (none :: waiting) test (seen, out)
      | some (.sequence b _) | some (.maybeThrow b _) => go n last waiting b (seen, out)
      | _ => (seen, out)

structure Collected where
  /-- What the variables are, in this function and in those around it. -/
  origins : TreeMap Nat Origin := {}
  found : Array Complaint := #[]

/-- What a function uses of the variables around it. `isInner` says that it is within the component, whose arrays of dependencies are looked at on the way. -/
partial def usesOf (reactive : Nat → Bool) (isInner : Bool) (f : Graph.Function Op Ask) : StateM Collected (List Used) := do
  let optional := optionalPlaces f
  -- its own variables, and what it uses so far
  let mut own : TreeSet Nat := if isInner then .ofList (f.params.map (·.place.id)) else {}
  let mut uses : List Used := []
  let mut memo : Option (List Given × Option Loc) := none
  let keep (x : Place) (o : Origin) : StateM Collected Unit := modify fun s => { s with origins := s.origins.insert x.id o }
  let isNew (own : TreeSet Nat) (u : Used) : Bool := match u with
    | .variable x .. => !own.contains x.id
    | .outside _ => true
  let from_ (own : TreeSet Nat) (xs : List Place) : StateM Collected (List Used) := do
    let s ← get
    return (xs.flatMap fun x => (s.origins[x.id]?.map Origin.uses).getD []).filter (isNew own)
  let declared (x : Place) : Origin := .one (.variable x [] x.loc)
  for b in f.blocks do
    for φ in b.phis do
      match ← from_ {} (φ.operands.map Prod.snd) with
      | [] => pure ()
      | [u] => keep φ.place (.one u)
      | us => keep φ.place (.all us)
    for i in b.instrs do
      match A.look i with
      | .loadGlobal b => keep i.lvalue (.one (.outside b.name))
      | .load x | .loadContext x =>
        if let some o := (← get).origins[x.id]? then
          keep i.lvalue (match o with
            | .one (.variable y p _) => .one (.variable y p x.loc)
            | o => o)
          if own.contains x.id then own := own.insert i.lvalue.id
      | .declare _ x =>
        keep x (declared x)
        own := own.insert x.id
      | .declareContext _ x => keep x (declared x)
      | .store kind x y | .storeContext kind x y =>
        if (A.look i matches .store ..) && (A.context.name x.decl).isNone then
          if let some o := (← get).origins[y.id]? then keep x o
        else
          uses := uses ++ (← from_ own [y])
          if kind != .reassign then
            keep x (declared x)
            own := own.insert x.id
      | .pattern kind _ parts x =>
        uses := uses ++ (← from_ own [x])
        if kind != .reassign then for p in parts do
          keep p.place (declared p.place)
          own := own.insert p.place.id
      | .loadProperty x p =>
        if (p matches .index _) || (A.types.isRef x && p == .name "current") then uses := uses ++ (← from_ own [x])
        else if let some (.one (.variable y path _)) := (← get).origins[x.id]? then
          keep i.lvalue (.one (.variable y (path ++ [{ property := p, optional := optional.getD x.id false }]) i.loc))
      | .function g | .objectMethod g =>
        let some g := A.inners[g]? | continue
        let inside ← usesOf reactive true g.graph
        keep i.lvalue (.all inside)
        uses := uses ++ inside.filter (isNew own)
      | .startMemoize _ wanted loc =>
        if !isInner then
          -- where a pass reads a dependency before, this is what it reads
          let origins := (← get).origins
          let wanted := wanted.filterMap fun d => match d.root with
            | .inr _ => some d
            | .inl x => match origins[x.id]? with
              | some (.one (.variable y p _)) => some { d with root := .inl y, path := p ++ d.path }
              | some (.one (.outside n)) => some { d with root := .inr n }
              | _ => if (A.context.name x.decl).isSome then some d else none
          memo := some (wanted, loc)
          uses := []
          own := {}
      | .finishMemoize _ x =>
        if let some (wanted, loc) := memo then
          if A.config.validateExhaustiveMemoizationDependencies then
            let all := uses ++ (← from_ own [x])
            modify fun s => { s with found := s.found ++ (wrongDependencies A reactive .memoDependencies .all all wanted loc).toArray }
          uses := []
          own := {}
          memo := none
      | .array xs =>
        let places := xs.filterMap Arg.place?
        let inside ← from_ {} places
        uses := uses ++ (← from_ own places)
        keep i.lvalue (.all inside (some i.loc))
      | .call g args | .callMethod _ g args =>
        if !isInner then if let some (category, report) := watched g then
          let s ← get
          let inside (x : Place) : Option (List Used × Option Loc) := match s.origins[x.id]? with
            | some (.all us loc) => some (us, loc)
            | _ => none
          let (fn, wanted) : Option (List Used × Option Loc) × Option (List Used × Option Loc) := match args with
            | .one fn :: .one wanted :: _ => (inside fn, inside wanted)
            | [.one fn] => (inside fn, if category == Category.memoDependencies then some ([], none) else none)
            | _ => (none, none)
          if let (some (all, _), some (wanted, loc)) := (fn, wanted) then
            let wanted : List Given := wanted.map fun
              | .variable x path loc => { root := .inl x, path, loc }
              | .outside n => { root := .inr n }
            modify fun s => { s with found := s.found ++ (wrongDependencies A reactive category report all wanted loc).toArray }
        -- the method itself isn't used, but for `props.render()`, which needs no more than `props.render`
        let isUsed (x : Place) : Bool := match A.look i with
          | .callMethod o .. => if A.types.hasShape o "BuiltInProps" then x.id != o.id else x.id != g.id
          | _ => true
        uses := uses ++ (← from_ own ((A.reads i).filter isUsed))
      | _ =>
        uses := uses ++ (← from_ own (A.reads i))
        own := own.insertMany ((A.writes i).map Place.id)
    uses := uses ++ (← from_ own (b.last.variables.filter fun x => !optional.contains x.id))
  return uses
where
  /-- The hooks that get an array of dependencies, and what is said about it. -/
  watched (g : Place) : Option (Category × Report) :=
    if ["BuiltInUseEffectHook", "BuiltInUseLayoutEffectHook", "BuiltInUseInsertionEffectHook"].any (A.types.isFunction g) then
      if A.config.validateExhaustiveEffectDependencies == .off then none else some (.effectExhaustiveDependencies, A.config.validateExhaustiveEffectDependencies)
    else if A.config.validateExhaustiveMemoizationDependencies && (A.types.hook? g).any fun h => h == "useMemo" || h == "useCallback" then some (.memoDependencies, .all)
    else none

/-- `reactive` says which variables can have another value next time. -/
def validateExhaustiveDependencies (reactive : Nat → Bool) (f : Graph.Function Op Ask) : List Complaint :=
  let start : Collected := { origins := .ofList (f.params.map fun p => (p.place.id, Origin.one (.variable p.place [] p.place.loc))) }
  ((usesOf A reactive false f).run start).2.found.toList

end

end ReactCompiler.Validate
