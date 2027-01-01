import ReactCompiler.Choose.Hidden
import ReactCompiler.Flow.Scopes
import Std.Data.TreeSet

/-!
# inferMutationAliasingEffects

What each instruction does with its values: which ones it makes, changes and freezes, and which ones it puts into others (`InferMutationAliasingEffects.ts`).

First comes what the kind of the instruction and the types say (`signature`). Then the function is gone through with what is known of each value: whether it can still be changed, and where it was
made. That drops what can't happen, and says more of the rest: who puts something into a frozen value changes nothing, and who changes one makes a mistake. It goes on until nothing new comes.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)

/-- What the instructions of a function do with its values, each by the variable that gets its value. -/
structure Doings where
  of : TreeMap Nat (List Fx) := {}
  /-- What a handler gets from a call that throws. -/
  thrown : TreeMap Nat Fx := {}
deriving Inhabited

/-- What is known of a function that is written within another one, after it was looked at. -/
structure Inner (Op Ask : Type) where
  graph : Graph.Function Op Ask
  /-- What it captures. The effect says whether a call can change it, or put it somewhere (`capture`). -/
  context : List Place
  doings : Doings := {}
  /-- What a call of it does. -/
  effects : List Fx := []
  ranges : TreeMap Nat Range := {}
deriving Inhabited

abbrev Inners (Op Ask : Type) := TreeMap Nat (Inner Op Ask)

/-- The variables that an instruction reads. A function reads those that it uses. -/
def reads {Op Ask : Type} (C : Context Op Ask) (inners : Inners Op Ask) (i : Graph.Instr Op) : List Place := match C.look i with
  | .function f | .objectMethod f => (inners[f]?.map Inner.context).getD i.action.reads
  | .declareContext .. => []
  | _ => i.action.reads

/-- The variables that it writes, also those that a function captures. -/
def writes {Op Ask : Type} (C : Context Op Ask) (i : Graph.Instr Op) : List Place := i.writes ++ match C.look i with
  | .declareContext _ x | .storeContext _ x _ | .updateContext x => if x.id = i.lvalue.id then [] else [x]
  | _ => []

def Doings.get (d : Doings) {Op : Type} (i : Graph.Instr Op) : List Fx := d.of.getD i.lvalue.id []

/-- What happens at the end of a block. -/
def Doings.last (d : Doings) {Op Ask : Type} (b : Graph.Block Op Ask) : List Fx := match b.last with
  | .maybeThrow _ (some _) => b.instrs.filterMap fun i => d.thrown[i.lvalue.id]?
  | _ => []

def Fx.key : Fx → String
  | .create x v r => s!"create:{x.id}:{repr v}:{repr r}"
  | .createFrom x y => s!"createFrom:{x.id}:{y.id}"
  | .createFunction cs f x => s!"function:{x.id}:{f}:{cs.map Place.id}"
  | .assign x y => s!"assign:{x.id}:{y.id}"
  | .alias x y => s!"alias:{x.id}:{y.id}"
  | .maybeAlias x y => s!"maybeAlias:{x.id}:{y.id}"
  | .capture x y => s!"capture:{x.id}:{y.id}"
  | .immutableCapture x y => s!"immutableCapture:{x.id}:{y.id}"
  | .apply r f m args x _ _ => s!"apply:{r.id}:{f.id}:{m}:{args.map fun | .one x => toString x.id | .spread x => s!"...{x.id}" | .hole => "_"}:{x.id}"
  | .freeze x r again => s!"freeze:{x.id}:{repr r}:{again}"
  | .mutate how c x _ => s!"mutate:{repr how}:{c}:{x.id}"
  | .mutateFrozen x w => s!"mutateFrozen:{x.id}:{w.loc.start}:{w.loc.stop}:{w.reason}"
  | .mutateGlobal x w => s!"mutateGlobal:{x.id}:{w.loc.start}:{w.loc.stop}:{w.reason}"
  | .impure x _ => s!"impure:{x.id}"
  | .render x => s!"render:{x.id}"

namespace Effects

/-! ## What is known of the values -/

/-- A value by where it was made. -/
abbrev Site := Nat

structure Abstract where
  kind : ValueKind
  reasons : List Reason
deriving DecidableEq, Inhabited

structure Values where
  kinds : TreeMap Site Abstract := {}
  /-- The values that a variable can have. -/
  vars : TreeMap Nat (List Site) := {}
deriving Inhabited

def joinKinds (a b : ValueKind) : ValueKind :=
  let either (k : ValueKind) : Bool := a = k || b = k
  if a = b then a
  else if either .maybeFrozen then .maybeFrozen
  else if either .mutable then if either .frozen then .maybeFrozen else if either .context then .context else .mutable
  else if either .context then if either .frozen then .maybeFrozen else .context
  else if either .frozen then .frozen
  else if either .global then .global
  else .primitive

def addAll {α : Type} [BEq α] (xs ys : List α) : List α := ys.foldl (fun xs y => if xs.contains y then xs else xs ++ [y]) xs

def Abstract.join (a b : Abstract) : Abstract := ⟨joinKinds a.kind b.kind, addAll a.reasons b.reasons⟩

/-- Nothing when `other` has nothing new. -/
def Values.join (v other : Values) : Option Values :=
  let (kinds, more) := other.kinds.foldl (init := (v.kinds, false)) fun (m, more) s b => match m[s]? with
    | some a => let c := a.join b; if c = a then (m, more) else (m.insert s c, true)
    | none => (m.insert s b, true)
  let (vars, more) := other.vars.foldl (init := (v.vars, more)) fun (m, more) x bs => match m[x]? with
    | some as => let cs := addAll as bs; if cs.length = as.length then (m, more) else (m.insert x cs, true)
    | none => (m.insert x bs, true)
  if more then some { kinds, vars } else none

/-! ## Where it's done -/

structure Env (Op Ask : Type) where
  config : Config
  types : Types
  context : Context Op Ask
  /-- The function is written within another one. -/
  isInner : Bool
  /-- Variables that are read before their declaration, each with the first place where that happens. -/
  hoisted : TreeMap Nat (Option Place)
  /-- What is left of an object that nobody changes, and that isn't changed itself. -/
  frozenRests : TreeSet Nat

structure State (Op Ask : Type) where
  inners : Inners Op Ask
  sites : TreeMap String Site := {}
  /-- The functions among the values. -/
  functions : TreeMap Site Nat := {}
  signatures : TreeMap Nat (List Fx) := {}
  /-- What a call comes to. It has to be the same each time, since there are new variables in it. -/
  applied : TreeMap String (Option (List Fx)) := {}
  /-- The variable for what was thrown, by the block that handles it. -/
  handlers : TreeMap Nat Place := {}
  done : Doings := {}
  /-- A number that no variable has. -/
  next : Nat

/-- While one instruction is looked at. -/
structure Step where
  values : Values
  /-- The variables that it has given a value. -/
  written : TreeSet Nat := {}
  out : Array Fx := #[]

abbrev M (Op Ask : Type) := ReaderT (Env Op Ask) (StateT (State Op Ask) (Except Refusal))
abbrev S (Op Ask : Type) := StateT Step (M Op Ask)

variable {Op Ask : Type}

def site (key : String) : M Op Ask Site := do
  match (← get).sites[key]? with
  | some s => return s
  | none => modifyGet fun s => (s.sites.size, { s with sites := s.sites.insert key s.sites.size })

def functionSite (f : Nat) (isExpression : Bool) : M Op Ask Site := do
  let s ← site s!"fn:{f}"
  if isExpression then modify fun t => { t with functions := t.functions.insert s f }
  return s

def inner (f : Nat) : M Op Ask (Inner Op Ask) := do
  match (← get).inners[f]? with
  | some i => return i
  | none => throw (Refusal.broken s!"the function {f} isn't there")

/-! ### Values of variables -/

def Values.sites (v : Values) (x : Place) : Except String (List Site) := match v.vars[x.id]? with
  | some ss => .ok ss
  | none => .error s!"{x.id} has no value"

def Values.kind (v : Values) (x : Place) : Except String Abstract := do
  match (← v.sites x).filterMap (v.kinds[·]?) with
  | a :: as => return as.foldl Abstract.join a
  | [] => throw s!"{x.id} has no value"

def kindOf (x : Place) : S Op Ask ValueKind := do return (← (← get).values.kind x).kind

def sitesOf (x : Place) : S Op Ask (List Site) := do (← get).values.sites x

def setKind (s : Site) (a : Abstract) : S Op Ask Unit := modify fun t => { t with values := { t.values with kinds := t.values.kinds.insert s a } }

def define (x : Place) (ss : List Site) : S Op Ask Unit := modify fun t => { t with values := { t.values with vars := t.values.vars.insert x.id ss } }

def push (e : Fx) : S Op Ask Unit := modify fun t => { t with out := t.out.push e }

/-- Says that it's no longer changed. The result says whether it could be. -/
partial def freeze (x : Place) (reason : Reason) : S Op Ask Bool := do
  if (← kindOf x) matches .frozen | .global | .primitive then return false
  for s in ← sitesOf x do
    setKind s ⟨.frozen, [reason]⟩
    let config := (← read).config
    if config.preserveManualMemoization || config.freezeFunctions then
      if let some f := (← getThe (State Op Ask)).functions[s]? then
        for y in (← (inner f : M Op Ask _)).context do discard (freeze y reason)
  return true

/-! ## Messages -/

def whyFrozen (a : Abstract) : String :=
  let has (r : Reason) : Bool := a.reasons.contains r
  if has .global then "Modifying a variable defined outside a component or hook is not allowed. Consider using an effect"
  else if has .jsxCaptured then "Modifying a value used previously in JSX is not allowed. Consider moving the modification before the JSX"
  else if has .context then "Modifying a value returned from 'useContext()' is not allowed."
  else if has .knownReturnSignature then "Modifying a value returned from a function whose return value should not be mutated"
  else if has .reactiveFunctionArgument then "Modifying component props or hook arguments is not allowed. Consider using a local variable instead"
  else if has .state then "Modifying a value returned from 'useState()', which should not be modified directly. Use the setter function to update instead"
  else if has .reducerState then "Modifying a value returned from 'useReducer()', which should not be modified directly. Use the dispatch function to update instead"
  else if has .effect then
    "Modifying a value used previously in an effect function or as an effect dependency is not allowed. Consider moving the modification before calling useEffect()"
  else if has .hookCaptured then "Modifying a value previously passed as an argument to a hook is not allowed. Consider moving the modification before calling the hook"
  else if has .hookReturn then "Modifying a value returned from a hook is not allowed. Consider moving the modification into the hook where the value is constructed"
  else "This modifies a variable that React considers immutable"

/-- The name of a variable in the source, or something else for one that has none there. -/
def called {Op Ask : Type} (C : Context Op Ask) (x : Place) (other : String) : String := ((C.name x.decl).map fun n => s!"`{n}`").getD other

/-- `assignsCurrent` is for `x.current = y`. -/
def cannotChange {Op Ask : Type} (C : Context Op Ask) (x : Place) (a : Abstract) (assignsCurrent : Bool) : Complaint where
  category := .immutability
  reason := "This value cannot be modified"
  description := some (whyFrozen a)
  notes := (some x.loc, s!"{called C x "value"} cannot be modified") ::
    if assignsCurrent then [(none, "Hint: If this value is a Ref (value returned by `useRef()`), rename the variable to end in \"Ref\".")] else []

/-- `first` is the place where it's used already. -/
def tooEarly {Op Ask : Type} (C : Context Op Ask) (x : Place) (first : Option Place) : Complaint :=
  let name := called C x "variable"
  { category := .immutability, reason := "Cannot access variable before it is declared"
    description := some s!"{called C x "This variable"} is accessed before it is declared, which prevents the earlier access from updating when this value changes over time"
    notes := ((first.filter (·.loc ≠ x.loc)).toList.map fun y => (some y.loc, s!"{name} accessed before it is declared")) ++ [(some x.loc, s!"{name} is declared here")] }

/-! ## Calls -/

/-- Going over something can change it, as with an iterator. Going over an array doesn't. -/
def goesOver (x : Place) : M Op Ask (List Fx) := do return if (← read).types.isCollection x then [] else [.mutate .transitive true x]

def spreadsIntoHook (x : Place) : Refusal := [.at .todo "Support spread syntax for hook arguments" x.loc]

def fresh (loc : Loc) : M Op Ask Place := modifyGet fun s => ({ id := s.next, loc }, { s with next := s.next + 1 })

/-- What a call does, with its own variables in place of those of the signature. Nothing when the arguments don't fit. -/
def substitute (a : Aliasing) (into receiver : Place) (args : List Arg) (context : List Place) (loc : Loc) : M Op Ask (Option (List Fx)) := do
  let .mk r params rest returns temporaries effects := a
  if args.length < params.length || (params.length < args.length && rest.isNone) then return none
  let mut names : TreeMap Nat (List Place) := ({} : TreeMap Nat (List Place)).insert r [receiver] |>.insert returns [into]
  let mut changed : List Nat := []
  let mut n := 0
  for arg in args do
    match arg, params[n]? with
    | .hole, _ => pure ()
    | .one x, some p => names := names.insert p [x]
    | arg, _ =>
      let some q := rest | return none
      for x in arg.place?.toList do
        names := names.insert q (names.getD q [] ++ [x])
        if arg matches .spread _ && !(← goesOver x).isEmpty then changed := x.id :: changed
    n := n + 1
  for x in context do names := names.insert x.id [x]
  for t in temporaries do names := names.insert t [← fresh receiver.loc]
  let all := names
  let get (x : Place) : List Place := all.getD x.id []
  let one (x : Place) : Option Place := match get x with
    | [y] => some y
    | _ => none
  let two (f : Place → Place → Fx) (x y : Place) : List Fx := (get x).flatMap fun x => (get y).map (f x)
  let mut out := []
  for e in effects do
    match e with
    | .assign x y => out := out ++ two .assign x y
    | .alias x y => out := out ++ two .alias x y
    | .maybeAlias x y => out := out ++ two .maybeAlias x y
    | .capture x y => out := out ++ two .capture x y
    | .immutableCapture x y => out := out ++ two .immutableCapture x y
    | .createFrom x y => out := out ++ two .createFrom x y
    | .mutateFrozen x w => out := out ++ (get x).map (.mutateFrozen · w)
    | .mutateGlobal x w => out := out ++ (get x).map (.mutateGlobal · w)
    | .impure x w => out := out ++ (get x).map (.impure · w)
    | .render x => out := out ++ (get x).map .render
    | .mutate how c x _ => out := out ++ (get x).map (.mutate how c ·)
    | .freeze x r _ =>
      if let some y := (get x).find? (changed.contains ·.id) then throw (spreadsIntoHook y)
      out := out ++ (get x).map (.freeze · r)
    | .create x v r => out := out ++ (get x).map (.create · v r)
    | .apply r f m args x s _ =>
      let (some r, some f, some x) := (one r, one f, one x) | return none
      let args := args.map fun
        | .one x => (one x).map .one
        | .spread x => (one x).map .spread
        | .hole => some .hole
      if args.any Option.isNone then return none
      out := out ++ [.apply r f m (args.filterMap id) x s loc]
    | .createFunction .. => throw (Refusal.broken "a function that is made by a signature")
  return some out

def canChange : Effect → Bool
  | .store | .mutateMaybe | .mutateIteratorMaybe | .mutate => true
  | _ => false

/-- No argument can be changed, and none is a function that changes what it gets. -/
def argumentsAreFixed (args : List Arg) : S Op Ask Bool := do
  let types := (← read).types
  for arg in args do
    let some x := arg.place? | continue
    if arg matches .one _ then if let some c := types.signature? (types.get x) then return !c.params.any canChange && !c.rest.any canChange
    unless (← kindOf x) matches .primitive | .frozen do return false
    for s in ← sitesOf x do
      if let some f := (← getThe (State Op Ask)).functions[s]? then
        let i ← (inner f : M Op Ask _)
        if i.graph.params.any fun p => (i.ranges[p.place.id]?).any fun (r : Range) => r.first + 1 < r.stop then return false
  return true

/-- A call of a function such as `Math.random`. -/
def unstable (name : Option String) (loc : Loc) : Complaint where
  category := .purity
  reason := "Cannot call impure function during render"
  description := some (((name.map fun n => s!"`{n}` is an impure function. ").getD "") ++
    "Calling an impure function can produce unstable results that update unpredictably when the component happens to re-render. (https://react.dev/reference/rules/components-and-hooks-must-be-pure#components-and-hooks-must-be-idempotent)")
  notes := [(some loc, "Cannot call impure function")]

/-- A function of a library that can't be used in a component that remembers. -/
def incompatible (why : String) (loc : Loc) : Complaint where
  category := .incompatibleLibrary
  reason := "Use of incompatible library"
  description := some ("This API returns functions which cannot be memoized without leading to stale UI. To prevent this, by default React Compiler will skip memoizing this component/hook. " ++
    "However, you may see issues if values from this API are passed to other components/hooks that are memoized")
  notes := [(some loc, why)]

/-- What a call does by the effects of its arguments. -/
def byEffects (c : Call) (into receiver : Place) (args : List Arg) (loc : Loc) : S Op Ask (List Fx) := do
  let mut out : List Fx := [.create into c.value c.reason]
  if c.impure && (← read).config.validateNoImpureFunctionsInRender && (!c.impureIfNoArgs || args.isEmpty) then
    out := out ++ [.impure receiver (unstable c.name loc)]
  if let some why := c.incompatible then throw [incompatible why receiver.loc]
  if c.changesOnlyForArgs then if ← argumentsAreFixed args then
    return out ++ .alias receiver into :: (args.filterMap Arg.place?).map (.immutableCapture · into)
  if c.callee != .capture then out := out ++ [.alias receiver into]
  let uses : List (Place × Effect) ← args.zipIdx.filterMapM fun (arg, n) => do
    let e := match arg, c.params[n]? with
      | .one _, some e => e
      | _, _ => c.rest.getD .mutateMaybe
    match arg with
    | .hole => return none
    | .one x => return some (x, e)
    | .spread x =>
      if e matches .mutate | .mutateMaybe then return some (x, e)
      if e = .freeze then throw (spreadsIntoHook x)
      return some (x, .mutateIteratorMaybe)
  let uses := (receiver, c.callee) :: uses
  for (x, e) in uses do
    match e with
    | .store => out := out ++ [.mutate .plain false x]
    | .mutateMaybe => out := out ++ [.mutate .transitive true x]
    | .mutateIteratorMaybe => out := out ++ (← (goesOver x : M Op Ask _)) ++ [.capture x into]
    | .freeze => out := out ++ [.freeze x c.reason]
    | .mutate => out := out ++ [.mutate .transitive false x]
    | .read => out := out ++ [.immutableCapture x into]
    | .capture | .unknown => pure ()
  let stores := (uses.filter (·.2 == .store)).map Prod.fst
  let captures := (uses.filter (·.2 == .capture)).map Prod.fst
  return out ++ if stores.isEmpty then captures.map (.alias · into) else captures.flatMap fun x => stores.map (.capture x)

/-! ## What happens, given the values -/

def begin (x : Place) : S Op Ask Unit := do
  if (← get).written.contains x.id then throw (Refusal.broken s!"{x.id} gets a value twice in one instruction")
  modify fun t => { t with written := t.written.insert x.id }

/-- A new value of its own. -/
def make (e : Fx) (x : Place) (a : Abstract) : S Op Ask Unit := do
  let s ← (site e.key : M Op Ask Site)
  setKind s a
  define x [s]

partial def apply (e : Fx) : S Op Ask Unit := do
  match e with
  | .freeze x r _ => push (.freeze x r (!(← freeze x r)))
  | .create x v r =>
    begin x
    make e x ⟨v, [r]⟩
    push e
  | .immutableCapture x _ => unless (← kindOf x) matches .global | .primitive do push e
  | .createFrom x y =>
    begin y
    let a ← (← get).values.kind x
    make e y a
    match a.kind with
    | .primitive | .global => push (.create y a.kind (a.reasons.headD .other))
    | .frozen =>
      push (.create y a.kind (a.reasons.headD .other))
      apply (.immutableCapture x y)
    | _ => push e
  | .createFunction captures f x =>
    begin x
    push e
    let i ← (inner f : M Op Ask _)
    let types := (← read).types
    let changes ← captures.anyM fun c => return (← kindOf c) matches .context | .mutable
    let tracked := i.effects.any (· matches .mutateFrozen .. | .mutateGlobal .. | .impure ..)
    let context ← i.context.mapM fun c => do
      if c.effect = .capture then if (← kindOf c) matches .primitive | .frozen | .global then return { c with effect := .read }
      return c
    modifyThe (State Op Ask) fun s => { s with inners := s.inners.insert f { i with context } }
    let s ← (site s!"fn:{f}" : M Op Ask Site)
    setKind s ⟨if changes || tracked || i.context.any types.isRefOrValue then .mutable else .frozen, []⟩
    define x [s]
    for c in captures do apply (.capture c x)
  | .maybeAlias x y | .alias x y | .capture x y =>
    if e matches .alias .. then if !(← get).written.contains y.id then throw (Refusal.broken s!"{y.id} has no value yet")
    let target ← kindOf y
    match ← kindOf x with
    | .maybeFrozen | .frozen => apply (.immutableCapture x y)
    | source =>
      let isContext : Bool := source = .context
      let isMutable : Bool := source = .mutable
      if (isMutable && target matches .mutable | .maybeFrozen) || e matches .maybeAlias .. then push e
      else if (isContext && target matches .context | .mutable | .maybeFrozen) || (isMutable && target = .context) then apply (.maybeAlias x y)
  | .assign x y =>
    begin y
    let a ← (← get).values.kind x
    match a.kind with
    | .frozen =>
      apply (.immutableCapture x y)
      make e y a
    | .global | .primitive => make e y a
    | _ =>
      define y (← sitesOf x)
      push e
  | .apply receiver function mutatesFunction args into signature loc =>
    -- a function that is written here: what it does is known
    if let [s] := ← sitesOf function then if let some f := (← getThe (State Op Ask)).functions[s]? then
      let i ← (inner f : M Op Ask _)
      let key := s!"fn{f}:{e.key}"
      let effects ← match (← getThe (State Op Ask)).applied[key]? with
        | some es => pure es
        | none => do
          let plain := (i.graph.params.filter (!·.rest)).map (·.place.id)
          let rest := (i.graph.params.find? (·.rest)).map (·.place.id)
          let other ← (fresh loc : M Op Ask Place)
          let es ← (substitute (.mk 0 plain (some (rest.getD other.id)) i.graph.returns.id [] i.effects) into receiver args i.context loc : M Op Ask _)
          modifyThe (State Op Ask) fun t => { t with applied := t.applied.insert key es }
          pure es
      if let some es := effects then
        apply (.mutate .transitive true function)
        for e in es do apply e
        return
    let known := signature.map Signature.call
    let effects ← match known.bind Call.aliasing with
      | none => pure none
      | some a => do
        let key := s!"known:{e.key}"
        match (← getThe (State Op Ask)).applied[key]? with
        | some es => pure es
        | none => do
          let es ← (substitute a into receiver args [] loc : M Op Ask _)
          modifyThe (State Op Ask) fun t => { t with applied := t.applied.insert key es }
          pure es
    match effects, known with
    | some es, _ => for e in es do apply e
    | none, some c => for e in ← byEffects c into receiver args loc do apply e
    | none, none =>
      -- an unknown function can change all that it gets, put any of it into any other one, and give any of it back
      apply (.create into .mutable .other)
      let all := .one receiver :: .one function :: args
      for arg in all do
        let some x := arg.place? | continue
        if x.id != function.id || mutatesFunction then apply (.mutate .transitive true x)
        if arg matches .spread _ then for e in ← (goesOver x : M Op Ask _) do apply e
        apply (.maybeAlias x into)
        for other in all do
          let some y := other.place? | continue
          if arg matches .one _ && y.id == x.id then continue
          apply (.capture x y)
  | .mutate how conditionally x assignsCurrent =>
    let env ← read
    if env.types.isRefOrValue x then return
    let a ← (← get).values.kind x
    if a.kind matches .mutable | .context then push e
    else if !conditionally && a.kind matches .frozen | .global | .maybeFrozen then
      match a.kind, env.hoisted[x.decl]? with
      | .frozen, some first | .maybeFrozen, some first => push (.mutateFrozen x (tooEarly env.context x first))
      | k, _ => push ((if k = .frozen then Fx.mutateFrozen else Fx.mutateGlobal) x (cannotChange env.context x a (how = .plain && assignsCurrent)))
  | .impure .. | .render _ | .mutateFrozen .. | .mutateGlobal .. => push e

/-! ## What the kind of an instruction says -/

def new (x : Place) (v : ValueKind := .mutable) : Fx := .create x v .other

/-- It changes the object itself, or an error. -/
def changes (x : Place) : Fx := .mutate .plain false x

/-- A variable is written that is declared outside of the component. -/
def outside (name : String) (loc : Loc) : Complaint where
  category := .globals
  reason := "Cannot reassign variables declared outside of the component/hook"
  description := some s!"Variable `{name}` is declared outside of the component/hook. Reassigning this value during render is a form of side effect, which can cause unpredictable behavior depending on when the component happens to re-render. If this variable is used in rendering, use useState instead. Otherwise, consider updating it in an effect. (https://react.dev/reference/rules/components-and-hooks-must-be-pure#side-effects-must-run-outside-of-render)"
  notes := [(some loc, s!"`{name}` cannot be reassigned")]

def isJsxType : Ty → Bool
  | .object (some s) => s == "BuiltInJsx"
  | _ => false

/-- What the instruction itself does. -/
def visible (i : Graph.Instr Op) : M Op Ask (List Fx) := do
  let env ← read
  let to := i.lvalue
  let types := env.types
  let sure := if env.config.hiddenCode then types.certain else types
  let primitive : List Fx := [new to .primitive]
  let call (receiver callee : Place) (mutates : Bool) (args : List Arg) : List Fx := [.apply receiver callee mutates args to ((types.signature? (types.get callee)).map Call.signature) i.loc]
  match env.context.look i with
  | .array xs =>
    let es ← xs.mapM fun
      | .one x => return [Fx.capture x to]
      | .spread x => return (← goesOver x) ++ [.capture x to]
      | .hole => return []
    return new to :: es.flatten
  | .object _ xs _ _ => return new to :: xs.map (.capture · to)
  | .extend x _ xs _ => return changes x :: xs.map (.capture · x) ++ [.assign x to]
  | .await x => return [new to, .mutate .transitive true x, .capture x to]
  | .new f xs => return call f f false xs
  | .call f xs => return call f f true xs
  | .callMethod x f xs => return call x f false xs
  | .deleteProperty x _ | .deleteElement x _ => return [new to .primitive, changes x]
  | .loadProperty x _ | .loadElement x _ => return if sure.isPrimitive to then primitive else [.createFrom x to]
  | .storeProperty x n y => return [.mutate .plain false x (n = .name "current" && types.get x matches .var _), .capture y x, new to .primitive]
  | .storeElement x _ y => return [changes x, .capture y x, new to .primitive]
  | .function f | .objectMethod f => return [.createFunction ((← inner f).context.filter (·.effect = .capture)) f to]
  | .getIterator x => return new to :: if types.isCollection x then [.capture x to] else [.alias x to, .mutate .transitive true x]
  | .iteratorNext it x => return [.mutate .plain true it, .createFrom x to]
  | .getProperties _ => return [new to]
  | .advance it x y => return [.mutate .plain true it, match x with
      | some x => .createFrom x y
      | none => new y .primitive, new to .primitive]
  | .close it _ => return [.mutate .plain true it, new to .primitive]
  | .loadForUpdate x _ y => return [new y .primitive, if sure.isPrimitive to then new to .primitive else .createFrom x to]
  | .jsx tag _ attributes children parts =>
    let all := tag.toList ++ attributes.map Prod.snd ++ children
    let shows (x : Place) : Bool := match types.get x with
      | .function _ r _ => isJsxType r || match r with
        | .phi ts => ts.any isJsxType
        | _ => false
      | _ => false
    return .create to .frozen .jsxCaptured :: all.flatMap (fun x => [.freeze x .jsxCaptured, .capture x to]) ++
      (tag.toList ++ children.filter fun x => !parts.any (·.id = x.id)).map .render ++ (attributes.filter fun (n, x) => n.isSome && shows x).map fun (_, x) => .render x
  | .jsxFragment children _ => return .create to .frozen .jsxCaptured :: children.flatMap fun x => [.freeze x .jsxCaptured, .capture x to]
  | .declare _ x => return [new x .primitive, new to .primitive]
  | .pattern _ _ parts x =>
    return parts.flatMap (fun p => if sure.isPrimitive p.place then [new p.place .primitive] else match p with
      | .one _ y => [.createFrom x y]
      | .rest y => [new y (if env.frozenRests.contains y.id then .frozen else .mutable), .capture x y]) ++ [.assign x to]
  | .loadContext x => return [.createFrom x to]
  | .declareContext kind x =>
    return (if !env.hoisted.contains x.decl || kind matches .hoistedConst | .hoistedLet | .hoistedFunction then new x else changes x) :: if x.id = to.id then [] else primitive
  | .storeContext kind x y => return [if kind = .reassign || env.hoisted.contains x.decl then changes x else new x, .capture y x, .assign y to]
  | .load x | .typeCast x => return [.assign x to]
  | .store _ x y => return [.assign y x, .assign y to]
  | .update x _ => return [new to .primitive, new x .primitive]
  | .updateContext x => return [new to .primitive, changes x]
  | .storeGlobal n x =>
    return [.mutateGlobal x (outside n i.loc), .assign x to]
  | .loadGlobal _ => return [.create to .global .global]
  | .startMemoize _ ds _ => return (if env.config.preserveManualMemoization then ds.filterMap fun d => d.root.getLeft?.map (.freeze · .hookCaptured) else []) ++ primitive
  | .finishMemoize _ x => return (if env.config.preserveManualMemoization then [.freeze x .hookCaptured] else []) ++ primitive
  -- it knows where it stopped. The original takes it for a value like a number
  | .regExp => return if env.config.hiddenCode then [new to] else primitive
  | .nextPropertyOf _ | .taggedTemplate _ | .binary .. | .debugger | .jsxText | .metaProperty | .primitive .. | .template _ | .unary .. | .unsupported => return primitive

/-- The same, and what code does that runs although nobody calls it. A hook can't get what such code changes, since nobody may change it after that. -/
def signature (i : Graph.Instr Op) : M Op Ask (List Fx) := do
  let env ← read
  let look := env.context.look i
  let hidden := if env.config.hiddenCode then look.hidden env.types.certain else []
  if let some x := hidden.head? then if let some f := (match look with | .call f _ | .callMethod _ f _ => some f | _ => none) then
    if (env.types.hook? f).isSome || env.types.isUse f then throw (spreadsIntoHook x)
  return hidden.map (.mutate .transitive true ·) ++ (← visible i)

/-! ## Before it begins -/

/-- The variables that are read before they are declared, with the first place where that happens. -/
def hoisted (C : Context Op Ask) (f : Graph.Function Op Ask) : TreeMap Nat (Option Place) :=
  let use (m : TreeMap Nat (Option Place)) (x : Place) := if m[x.decl]? = some none then m.insert x.decl (some x) else m
  f.blocks.foldl (init := {}) fun m b =>
    let m := b.instrs.foldl (init := m) fun m i => match C.look i with
      | .declareContext kind x => if kind matches .hoistedConst | .hoistedLet | .hoistedFunction then m.insert x.decl none else m
      | .storeContext _ x y => use (use m x) y
      | _ => i.action.reads.foldl use m
    b.last.variables.foldl use m

/-- In `const { a, ...rest } = props`: what is left, when nobody changes it directly. It is as frozen as `props` is. -/
def frozenRests (C : Context Op Ask) (types : Types) (f : Graph.Function Op Ask) : TreeSet Nat :=
  let fixed : TreeSet Nat := .ofList (((if f.kind = .component then f.params.take 1 else f.params).filter (!·.rest)).map (·.place.id))
  let drop (m : TreeMap Nat Nat) (xs : List Place) := xs.foldl (fun m x => match m[x.id]? with | some r => m.erase r | none => m) m
  let (_, rests) := f.blocks.foldl (init := (fixed, ({} : TreeMap Nat Nat))) fun (fixed, m) b =>
    let m := b.phis.foldl (fun m φ => drop m (φ.operands.map Prod.snd)) m
    b.instrs.foldl (init := (fixed, m)) fun (fixed, m) i => match C.look i with
      | .pattern kind isArray parts x =>
        if !fixed.contains x.id || !(kind matches .let | .const) || isArray then (fixed, m)
        else (fixed, parts.foldl (fun m p => match p with | .rest y => m.insert y.id y.id | _ => m) m)
      | .load x => (fixed, match m[x.id]? with | some r => m.insert i.lvalue.id r | none => m)
      | .store _ x y => (fixed, match m[y.id]? with | some r => (m.insert i.lvalue.id r).insert x.id r | none => m)
      | .jsx .. | .jsxFragment .. | .loadProperty .. => (fixed, m)
      | .call f _ | .callMethod _ f _ =>
        if (types.hook? f).isSome then (if types.isRefOrValue i.lvalue then fixed else fixed.insert i.lvalue.id, m) else (fixed, drop m i.action.reads)
      | _ => (fixed, drop m i.action.reads)
  rests.foldl (fun s k v => if k = v then s.insert k else s) {}

/-! ## The whole function -/

def block (b : Graph.Block Op Ask) (start : Values) : M Op Ask Values := do
  let env ← read
  let mut v := start
  for φ in b.phis do
    let ss := φ.operands.foldl (fun ss (_, x) => addAll ss (v.vars.getD x.id [])) ([] : List Site)
    unless ss.isEmpty do v := { v with vars := v.vars.insert φ.place.id ss }
  for i in b.instrs do
    let sig ← match (← get).signatures[i.id]? with
      | some s => pure s
      | none => do
        let s ← signature i
        modify fun t => { t with signatures := t.signatures.insert i.id s }
        pure s
    -- a function that changes something frozen is a mistake already where it's made
    let early ← match env.context.look i with
      | .function f | .objectMethod f => do
        discard (functionSite f (env.context.look i matches .function _))
        let inside ← inner f
        inside.effects.filterMapM fun
          | .mutate how false x assignsCurrent => do
            if !inside.context.any (·.id = x.id) then return none
            let a ← v.kind x
            return if a.kind = .frozen then some (Fx.mutateFrozen x (cannotChange env.context x a (how = .plain && assignsCurrent))) else none
          | _ => return none
      | _ => pure []
    let ((), s) ← (sig.forM apply).run { values := v, out := early.toArray }
    if s.values.vars[i.lvalue.id]? |>.isNone then throw (Refusal.broken s!"the instruction {i.id} gives {i.lvalue.id} no value")
    v := s.values
    modify fun t => { t with done := { t.done with of := t.done.of.insert i.lvalue.id s.out.toList } }
  match b.last with
  | .try _ (some x) h _ =>
    modify fun t => { t with handlers := t.handlers.insert h x }
    -- React Compiler declares the variable before the statement
    if !v.vars.contains x.id then
      let s ← site s!"var:{x.id}"
      v := { kinds := v.kinds.insert s ⟨.primitive, [.other]⟩, vars := v.vars.insert x.id [s] }
  | .maybeThrow _ (some h) =>
    if let some x := (← get).handlers[h.block]? then
      for i in b.instrs do
        -- only a call can throw a value that one of its arguments has
        if env.context.look i matches .call .. | .callMethod .. then
          v := { v with vars := v.vars.insert x.id (addAll (← v.sites x) (← v.sites i.lvalue)) }
          let changes := (← v.kind i.lvalue).kind matches .mutable | .context
          modify fun t => { t with done := { t.done with thrown := if changes then t.done.thrown.insert i.lvalue.id (.alias i.lvalue x) else t.done.thrown.erase i.lvalue.id } }
  | _ => pure ()
  return v

def go (f : Graph.Function Op Ask) : M Op Ask Unit := do
  let env ← read
  let mut v : Values := {}
  let enter (v : Values) (x : Place) (a : Abstract) : M Op Ask Values := do
    let s ← site s!"var:{x.id}"
    return { kinds := v.kinds.insert s a, vars := v.vars.insert x.id [s] }
  for x in f.context do v ← enter v x ⟨.context, [.other]⟩
  let param : Abstract := if env.isInner then ⟨.mutable, [.other]⟩ else ⟨.frozen, [.reactiveFunctionArgument]⟩
  for (p, n) in f.params.zipIdx do v ← enter v p.place (if f.kind = .component && n = 1 then ⟨.mutable, [.other]⟩ else param)
  let mut waiting : TreeMap Nat Values := ({} : TreeMap Nat Values).insert f.entry v
  let mut before : TreeMap Nat Values := {}
  let mut rounds := 0
  while !waiting.isEmpty do
    rounds := rounds + 1
    if 100 < rounds then throw (Refusal.broken "it doesn't come to an end")
    for b in f.blocks do
      let some now := waiting[b.id]? | continue
      waiting := waiting.erase b.id
      before := before.insert b.id now
      let after ← block b now
      for n in b.last.successors do
        match waiting[n]? with
        | some w => waiting := waiting.insert n ((w.join after).getD w)
        | none => match before[n]? with
          | some w => if let some w := w.join after then waiting := waiting.insert n w
          | none => waiting := waiting.insert n after

end Effects

open Effects in
/-- What the instructions of `f` do, and what is known of the functions within it then. `isInner` says that `f` is within another function. -/
def inferMutationAliasingEffects {Op Ask : Type} (config : Config) (C : Context Op Ask) (types : Types) (isInner : Bool) (next : Nat) (inners : Inners Op Ask) (f : Graph.Function Op Ask) :
    Except Refusal (Doings × Inners Op Ask × Nat) := do
  let env : Env Op Ask := { config, types, context := C, isInner, hoisted := hoisted C f, frozenRests := if config.hiddenCode then {} else frozenRests C types f }
  let ((), s) ← ((go f).run env).run { inners, next }
  return (s.done, s.inners, s.next)

end ReactCompiler.Choose
