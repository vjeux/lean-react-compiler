import ReactCompiler.Choose.InferMutationAliasingEffects

/-!
# propagateScopeDependenciesHIR

What each scope needs from before it, and what it gives to those after it (`PropagateScopeDependenciesHIR.ts`, `CollectHoistablePropertyLoads.ts`, `CollectOptionalChainDependencies.ts` and
`DeriveMinimalDependenciesHIR.ts`).

A scope that reads `props.a` depends on that, and not on all of `props`. Whether it is another one is asked before the scope, also in a run that wouldn't come to the place where the scope reads
it. So `a.b` is only a dependency when `a` can't be `undefined` there: because every run reads something from it anyway. Otherwise it is `a`.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)

namespace Needs

structure Env (Op Ask : Type) where
  config : Config
  context : Context Op Ask
  types : Types
  inners : Inners Op Ask
  scopes : Scopes
  /-- The variables whose values can be others next time. -/
  reactive : TreeSet Nat

variable {Op Ask : Type}

def Env.inner (E : Env Op Ask) (n : Nat) : Option (Graph.Function Op Ask) := (E.inners[n]?.map Inner.graph) <|> E.context.function n

def Env.look (E : Env Op Ask) (i : Graph.Instr Op) : Look := E.context.look i

def Env.reads (E : Env Op Ask) (i : Graph.Instr Op) : List Place := Choose.reads E.context E.inners i

def Env.whole (E : Env Op Ask) (x : Place) : Dependency := { place := { x with reactive := E.reactive.contains x.id }, loc := x.loc }

/-- A block by its function and its number. The function itself is 0, and `n + 1` is the nested one with the number `n`. -/
abbrev At := Nat × Nat

abbrev AtMap (α : Type) := TreeMap At α (fun a b => (compare a.1 b.1).then (compare a.2 b.2))

/-! ## Where the scopes are -/

inductive Edge (Ask : Type) where
  | begins (s : Scope Ask) (pruned : Bool)
  | ends (s : Scope Ask) (pruned : Bool)

/-- By the first block of a scope, and by the one after it. -/
def edges (f : Graph.Function Op Ask) : TreeMap Nat (Edge Ask) := f.blocks.foldl (init := {}) fun m b => match b.last with
  | .scope s first after => (m.insert first (.begins s false)).insert after (.ends s false)
  | .prunedScope s first after => (m.insert first (.begins s true)).insert after (.ends s true)
  | _ => m

/-- Variables that are loaded in a scope and used after it (`findTemporariesUsedOutsideDeclaringScope`). -/
def usedOutside (E : Env Op Ask) (f : Graph.Function Op Ask) : TreeSet Nat :=
  let edges := edges f
  (f.blocks.foldl (init := (([] : List (Nat × Bool)), ({} : TreeMap Nat Nat), ({} : TreeSet Nat))) fun (active, made, out) b =>
    let active := match edges[b.id]? with
      | some (.begins s pruned) => (s.id, pruned) :: active
      | some (.ends _ _) => active.tail
      | none => active
    let use (made : TreeMap Nat Nat) (out : TreeSet Nat) (x : Place) : TreeSet Nat := match made[x.decl]? with
      | some c => if active.any (·.1 = c) then out else out.insert x.decl
      | none => out
    let (made, out) := b.instrs.foldl (init := (made, out)) fun ((made, out) : TreeMap Nat Nat × TreeSet Nat) i =>
      let out := (E.reads i).foldl (use made) out
      match active, E.look i with
      | (c, false) :: _, .load _ | (c, false) :: _, .loadContext _ | (c, false) :: _, .loadProperty .. => (made.insert i.lvalue.decl c, out)
      | _, _ => (made, out)
    (active, made, b.last.variables.foldl (use made) out)).2.2

/-! ## What the temporaries are -/

abbrev Temporaries := TreeMap Nat Dependency

def property (E : Env Op Ask) (temps : Temporaries) (x : Place) (name : Property) (loc : Loc) : Dependency :=
  let d := temps.getD x.id (E.whole x)
  { d with path := d.path ++ [{ property := name, loc }], loc }

/-- The temporaries that a variable or a property was loaded into, when they can as well be loaded where they are used (`collectTemporariesSidemap`). `outer` is the instruction that makes the
function, when this is a nested one. -/
partial def temporaries (E : Env Op Ask) (outside : TreeSet Nat) (f : Graph.Function Op Ask) (outer : Option Nat) (temps : Temporaries) : Temporaries :=
  f.blocks.foldl (init := temps) fun temps b => b.instrs.foldl (init := temps) fun temps i =>
    let n := outer.getD i.id
    let here := !outside.contains i.lvalue.decl
    let load (x : Place) : Temporaries :=
      if here && (E.context.name i.lvalue.decl).isNone && (E.context.name x.decl).isSome && (outer.isNone || f.context.any (·.id = x.id)) then temps.insert i.lvalue.id { E.whole x with loc := i.loc } else temps
    match E.look i with
    | .loadProperty x name => if here && (outer.isNone || temps.contains x.id) then temps.insert i.lvalue.id (property E temps x name i.loc) else temps
    | .load x => load x
    | .loadContext x => match E.scopes.of[x.id]?.bind (E.scopes.ranges[·]?) with
      | some r => if r.stop ≤ n then load x else temps
      | none => temps
    | .function g | .objectMethod g => match E.inner g with
      | some g => temporaries E outside g (some n) temps
      | none => temps
    | _ => temps

/-! ## Optional chains -/

structure Chains where
  seen : AtMap Unit := {}
  /-- What a temporary in a chain is, such as `a?.b`. -/
  read : Temporaries := {}
  /-- The instructions that only belong to a chain, by their variables. -/
  stores : TreeSet Nat := {}
  /-- The branches that do, by the variables that they look at. -/
  tests : TreeSet Nat := {}
  /-- What is no `undefined` at the beginning of a block. In `a?.b.c` that's `a?.b`, where `c` is read. -/
  objects : AtMap Dependency := {}

/-- The chain that ends with this block, if it only reads properties. Gives the variable that its value is in. -/
partial def chain (E : Env Op Ask) (k : Nat) (blocks : Graph.BlockMap Op Ask) (b : Graph.Block Op Ask) : StateM Chains (Option Nat) := do
  let .optional isOptional test _ := b.last | return none
  modify fun s => { s with seen := s.seen.insert (k, b.id) () }
  let some t := blocks[test]? | return none
  let base : Option (Dependency × Graph.Terminal Ask) ← (match t.last with
    | .branch .. => do
      let first :: rest := t.instrs | return none
      let .load x := E.look first | return none
      let path := rest.foldl (init := some (([] : List PathStep), first.lvalue.id)) fun s i => s.bind fun (path, x) => match E.look i with
        | .loadProperty y name => if y.id = x then some (path ++ [{ property := name, loc := i.loc }], i.lvalue.id) else none
        | _ => none
      return path.map fun (path, _) => ({ E.whole x with path }, t.last)
    | .optional _ _ after => do
      let some t' := blocks[after]? | return none
      let .branch _ x .. := t'.last | return none
      let some y ← chain E k blocks t | return none
      if x.id != y then return none
      let some d := (← get).read[y]? | return none
      if !isOptional then modify fun s => { s with objects := s.objects.insert (k, b.id) d }
      return some (d, t'.last)
    | _ => pure none)
  let some (d, .branch _ x yes ..) := base | return none
  let some c := blocks[yes]? | return none
  let ([i, j], .goto .break _) := (c.instrs, c.last) | return none
  let (.loadProperty _ name, .store _ y _) := (E.look i, E.look j) | return none
  let d := { d with path := d.path ++ [{ property := name, optional := isOptional, loc := i.loc }], loc := i.loc }
  modify fun s => { s with stores := s.stores.insert j.lvalue.id, tests := s.tests.insert x.id, read := (s.read.insert y.id d).insert i.lvalue.id d }
  return some y.id

/-- All chains in a function and those within it (`collectOptionalChainSidemap`). -/
partial def chains (E : Env Op Ask) (k : Nat) (f : Graph.Function Op Ask) : StateM Chains Unit := do
  let blocks := Graph.blockMap f.blocks
  for b in f.blocks do
    for i in b.instrs do
      match E.look i with
      | .function n | .objectMethod n => if let some g := E.inner n then chains E (n + 1) g
      | _ => pure ()
    if let .optional .. := b.last then if !(← get).seen.contains (k, b.id) then discard (chain E k blocks b)

/-! ## Functions that are called for sure -/

structure Calls where
  /-- The function that a variable has, in the order in which they come. -/
  temps : TreeMap Nat Nat := {}
  order : Array Nat := #[]
  /-- What a function calls. -/
  calls : TreeMap Nat (TreeSet Nat) := {}

def Calls.set (s : Calls) (x n : Nat) : Calls := { s with temps := s.temps.insert x n, order := if s.temps.contains x then s.order else s.order.push x }

/-- The functions of which one can think that they are called when `f` is: also when React gets them (`getAssumedInvokedFunctions`). -/
partial def called (E : Env Op Ask) (f : Graph.Function Op Ask) : StateM Calls (TreeSet Nat) := do
  for b in f.blocks do
    for i in b.instrs do
      match E.look i with
      | .function n => modify (·.set i.lvalue.id n)
      | .store _ x y => if let some n := (← get).temps[y.id]? then modify (·.set x.id n)
      | .load x => if let some n := (← get).temps[x.id]? then modify (·.set i.lvalue.id n)
      | _ => pure ()
  let mut out : TreeSet Nat := {}
  for b in f.blocks do
    for i in b.instrs do
      let temps := (← get).temps
      let given (xs : List Place) : List Nat := xs.filterMap fun x => temps[x.id]?
      match E.look i with
      | .call callee args => match temps[callee.id]? with
        | some n => out := out.insert n
        | none => if (E.types.hook? callee).isSome then out := out.insertMany (given (args.filterMap fun | .one x => some x | _ => none))
      | .jsx _ _ attributes children _ => out := out.insertMany (given ((attributes.filter (·.1.isSome)).map Prod.snd ++ children))
      | .function n => if let some g := E.inner n then
          let more ← called E g
          modify fun s => { s with calls := s.calls.insert n ((s.calls.getD n {}).insertMany more) }
      | _ => pure ()
    if let .return _ x := b.last then if let some n := (← get).temps[x.id]? then out := out.insert n
  let s ← get
  for x in s.order do
    if let some n := s.temps[x]? then if out.contains n then out := out.insertMany (s.calls.getD n {})
  return out

/-! ## What is no `undefined` -/

/-- Dependencies by their text. -/
abbrev Paths := TreeMap String Dependency

def text (d : Dependency) : String := d.path.foldl (init := toString d.place.id) fun s p => s ++ (if p.optional then "\n?" else "\n.") ++ match p.property with
  | .name n => n
  | .index n => s!"[{n}]"

def Paths.add (s : Paths) (d : Dependency) : Paths := s.insertIfNew (text d) d

/-- `a?.b` is `a.b` when `a` is there (`reduceMaybeOptionalChains`). -/
partial def Paths.reduce (s : Paths) : Paths :=
  let one (d : Dependency) : Option Dependency :=
    let (path, isNew) := d.path.foldl (init := (([] : List PathStep), false)) fun (path, isNew) p =>
      if p.optional && s.contains (text { d with path }) then (path ++ [{ p with optional := false }], true) else (path ++ [p], isNew)
    if isNew then some { d with path } else none
  match s.toList.findSome? fun (k, d) => if d.path.any (·.optional) then (one d).map ((k, ·)) else none with
  | some (k, d) => (Paths.add (s.erase k) d).reduce
  | none => s

/-- What a block knows, it knows from all that come before it, or from all that come after it (`propagateNonNull`). Of those that go on at the moment nothing is known. -/
partial def spread (next : Nat → List Nat) (b : Nat) : StateM (TreeMap Nat Paths × TreeMap Nat Bool) Bool := do
  if (← get).2.contains b then return false
  modify fun (nodes, done) => (nodes, done.insert b false)
  let mut changed := false
  for c in next b do
    if !(← get).2.contains c then if ← spread next c then changed := true
  let (nodes, done) ← get
  let common : Paths := match (next b).filterMap fun c => if done[c]? = some true then nodes[c]? else none with
    | [] => {}
    | s :: ss => s.filter fun k _ => ss.all (·.contains k)
  let old := nodes.getD b {}
  let new := (common.foldl (fun s _ d => s.add d) old).reduce
  modify fun (nodes, done) => (nodes.insert b new, done.insert b true)
  return changed || new.size != old.size || old.any fun k _ => !new.contains k

partial def spreadAll (f : Graph.Function Op Ask) (nodes : TreeMap Nat Paths) : TreeMap Nat Paths :=
  let before : TreeMap Nat (List Nat) := .ofList (f.blocks.map fun b => (b.id, b.preds.eraseDups))
  let after : TreeMap Nat (List Nat) := f.blocks.foldl (init := {}) fun m b => (before.getD b.id []).foldl (fun m p => m.insert p (m.getD p [] ++ [b.id])) m
  let pass (next : TreeMap Nat (List Nat)) (order : List Nat) (nodes : TreeMap Nat Paths) : Bool × TreeMap Nat Paths :=
    let (changed, (nodes, _)) := (order.foldlM (init := false) fun changed b => do return (← spread (next.getD · []) b) || changed : StateM _ Bool).run (nodes, {})
    (changed, nodes)
  let rec go : Nat → TreeMap Nat Paths → TreeMap Nat Paths
    | 0, nodes => nodes
    | n + 1, nodes =>
      let (changed, nodes) := pass before (f.blocks.map Graph.Block.id) nodes
      let (changed', nodes) := pass after (f.blocks.reverse.map Graph.Block.id) nodes
      if changed || changed' then go n nodes else nodes
  go 100 nodes

/-- Nobody changes it any more at the instruction `n`. In a nested function that is so for the variables `captured`. -/
def fixed (E : Env Op Ask) (params : TreeSet Nat) (captured : Option (TreeSet Nat)) (n : Nat) (x : Place) : Bool := match captured with
  | some s => s.contains x.id
  | none => params.contains x.id || !((E.scopes.of[x.id]?.bind (E.scopes.ranges[·]?)).any (·.has n) && (E.scopes.origin[x.id]?.bind (E.scopes.ranges[·]?)).any fun (r : Range) => r.first + 1 < r.stop)

/-- For each block of a function: what is no `undefined` there, since somebody reads from it (`collectHoistablePropertyLoads`). -/
partial def objects (E : Env Op Ask) (temps : Temporaries) (chains : Chains) (called params : TreeSet Nat) (captured : Option (TreeSet Nat)) (k : Nat) (f : Graph.Function Op Ask) : TreeMap Nat Paths :=
  let known : Paths := match f.kind, f.params with
    | .component, p :: _ => if p.rest then {} else Paths.add {} { E.whole p.place with place := { p.place with reactive := true } }
    | _, _ => {}
  spreadAll f (f.blocks.foldl (init := {}) fun nodes b =>
    let s := match chains.objects[(k, b.id)]? with
      | some d => known.add d
      | none => known
    nodes.insert b.id (b.instrs.foldl (init := s) fun s i =>
      let isFixed := fixed E params captured i.id
      let read (d : Option Dependency) : Paths := match d with
        | some d => if isFixed d.place then s.add d else s
        | none => s
      match E.look i with
      | .loadProperty x _ => read (some (temps.getD x.id (E.whole x)))
      | .pattern _ _ _ x | .loadElement x _ => read temps[x.id]?
      | .function n => match E.inner n with
        | some g => if called.contains n then
            let captured := captured.getD (.ofList ((g.context.filter isFixed).map Place.id))
            ((objects E temps chains called params (some captured) (n + 1) g).getD g.entry {}).foldl (fun s _ d => s.add d) s
          else s
        | none => s
      | .startMemoize _ ds _ => if !E.config.preserveManualMemoization then s else ds.foldl (init := s) fun s d => match d.root with
          | .inl x =>
            let plain := (d.path.takeWhile (!·.optional)).length
            if !isFixed x then s else (List.range plain).foldl (fun s n => s.add { E.whole x with path := d.path.take n }) s
          | .inr _ => s
      | _ => s))

/-! ## The smallest dependencies -/

/-- What is read from a variable, in the order in which it came. -/
inductive Tree (α : Type) where
  | node (value : α) (parts : List (Property × Tree α))

def Tree.value {α : Type} : Tree α → α
  | .node a _ => a

def Tree.part? {α : Type} (p : Property) : Tree α → Option (Tree α)
  | .node _ parts => parts.lookup p

def Tree.withPart {α : Type} (t : Tree α) (p : Property) (u : Tree α) : Tree α := match t with
  | .node a parts => .node a (if parts.any (·.1 = p) then parts.map fun (q, v) => if q = p then (q, u) else (q, v) else parts ++ [(p, u)])

def Tree.withValue {α : Type} (a : α) : Tree α → Tree α
  | .node _ parts => .node a parts

/-- Whether something can be read from it without a question mark. -/
def hoistable (path : List PathStep) : Bool := !(path.head?).any (·.optional)

def Tree.addPath (t : Tree Bool) : List PathStep → Tree Bool
  | [] => t
  | p :: path => t.withPart p.property (((t.part? p.property).getD (.node (hoistable path) [])).addPath path)

structure Access where
  optional : Bool
  /-- The scope needs it, and not only something in it. -/
  needed : Bool

def Access.join (a b : Access) : Access := ⟨a.optional && b.optional, a.needed || b.needed⟩

/-- A scope reads this. `safe` says from what one can read before it. -/
def Tree.need (t : Tree Access) (safe : Option (Tree Bool)) : List PathStep → Tree Access
  | [] => t.withValue (t.value.join ⟨true, true⟩)
  | p :: path =>
    let isSafe := safe.any Tree.value
    if !p.optional && !isSafe then t.withValue (t.value.join ⟨true, true⟩)
    else
      let a : Access := ⟨p.optional && !isSafe, false⟩
      let u := match t.part? p.property with
        | some u => u.withValue (u.value.join a)
        | none => .node a []
      t.withPart p.property (u.need (safe.bind (·.part? p.property)) path)

partial def Tree.needed (path : List PathStep) : Tree Access → List (List PathStep)
  | .node a parts => if a.needed then [path] else parts.flatMap fun (p, t) => t.needed (path ++ [{ property := p, optional := t.value.optional }])

/-- `ds` in as few dependencies as possible (`ReactiveScopeDependencyTreeHIR`). -/
def smallest (safe : Paths) (ds : Array Dependency) : List Dependency :=
  let safe : TreeMap Nat (Tree Bool) := safe.foldl (init := {}) fun m _ d => m.insert d.place.id ((m.getD d.place.id (.node (hoistable d.path) [])).addPath d.path)
  let (order, trees) := ds.foldl (init := ((#[] : Array Dependency), ({} : TreeMap Nat (Tree Access)))) fun (order, m) d =>
    let t := m.getD d.place.id (.node ⟨false, false⟩ [])
    (if m.contains d.place.id then order else order.push d, m.insert d.place.id (t.need safe[d.place.id]? d.path))
  order.toList.flatMap fun d => match trees[d.place.id]? with
    | some t => (t.needed []).map fun path => { d with path }
    | none => []

/-! ## What the scopes read -/

structure Collected (Ask : Type) where
  /-- Where a variable of the source is declared: the instruction, and the scopes around it, the innermost one first. -/
  declared : TreeMap Nat (Nat × List Nat) := {}
  /-- And where a version of it is. -/
  written : TreeMap Nat (Nat × List Nat) := {}
  active : List (Scope Ask) := []
  /-- What each of them has read so far. -/
  reads : List (Array Dependency) := []
  needs : Array (Nat × Array Dependency) := #[]
  /-- The result for each scope: what it makes for others, and the variables of others that it writes. -/
  declarations : TreeMap Nat (List (Place × Nat)) := {}
  reassignments : TreeMap Nat (List Place) := {}

/-- It was there before the scope. -/
def Collected.isBefore (E : Env Op Ask) (s : Collected Ask) (d : Dependency) : Bool :=
  !E.types.isRefValue d.place && !(E.types.get d.place matches .method) && match s.written[d.place.id]? <|> s.declared[d.place.decl]?, s.active with
    | some (n, _), c :: _ => n < c.first
    | _, _ => false

def Collected.need (E : Env Op Ask) (s : Collected Ask) (d : Dependency) : Collected Ask := if s.isBefore E d then match s.reads with
    | ds :: rest => { s with reads := ds.push d :: rest }
    | [] => s
  else s

def Collected.visit (E : Env Op Ask) (s : Collected Ask) (d : Dependency) : Collected Ask :=
  -- a scope that is over gives it
  let s := match s.declared[d.place.decl]? with
    | some (_, owner :: others) => (owner :: others).foldl (init := s) fun (s : Collected Ask) c =>
        let ds := s.declarations.getD c []
        if s.active.any (·.id = c) || ds.any (·.1.decl = d.place.decl) then s else { s with declarations := s.declarations.insert c (ds ++ [(d.place, owner)]) }
    | _ => s
  -- what is in a ref is no dependency
  s.need E (if E.types.isRef d.place && d.path.head?.map PathStep.property = some (.name "current") then { d with path := [] } else d)

def Collected.declare (s : Collected Ask) (isInner : Bool) (n : Nat) (x : Place) : Collected Ask := if isInner then s else
  let here := (n, s.active.map Scope.id)
  { s with declared := s.declared.insertIfNew x.decl here, written := s.written.insert x.id here }

def Collected.reassign (E : Env Op Ask) (s : Collected Ask) (x : Place) : Collected Ask := match s.active with
  | c :: _ =>
    let xs := s.reassignments.getD c.id []
    if !xs.any (·.decl = x.decl) && s.isBefore E (E.whole x) then { s with reassignments := s.reassignments.insert c.id (xs ++ [x]) } else s
  | [] => s

partial def collect (E : Env Op Ask) (temps : Temporaries) (chains : Chains) (edges : TreeMap Nat (Edge Ask)) (isInner : Bool) (f : Graph.Function Op Ask) (s : Collected Ask) : Collected Ask :=
  let use (s : Collected Ask) (x : Place) : Collected Ask := s.visit E (temps.getD x.id (E.whole x))
  f.blocks.foldl (init := s) fun s b =>
    let edge : Option (Edge Ask) := if isInner then none else edges[b.id]?
    let s : Collected Ask := match edge with
      | some (.begins c _) => { s with active := c :: s.active, reads := #[] :: s.reads }
      | some (.ends c pruned) =>
        let ds := s.reads.headD #[]
        let s := ds.foldl (Collected.need E) { s with active := s.active.tail, reads := s.reads.tail }
        if pruned then s else { s with needs := s.needs.push (c.id, ds) }
      | none => s
    let s := b.phis.foldl (fun s φ => φ.operands.foldl (fun s (_, x) => match temps[x.id]? with | some d => s.visit E d | none => s) s) s
    let s := b.instrs.foldl (init := s) fun s i =>
      let declare (s : Collected Ask) (x : Place) := s.declare isInner i.id x
      let look := E.look i
      -- a variable that is only announced here is declared later
      let isAnnounced := match look with
        | .declareContext k x => x.id = i.lvalue.id && (k matches .hoistedConst | .hoistedLet | .hoistedFunction)
        | _ => false
      let s := if isAnnounced then s else declare s i.lvalue
      match look with
      | .function n | .objectMethod n => match E.inner n with
        | some g => collect E temps chains edges true g s
        | none => s
      | _ => if chains.stores.contains i.lvalue.id || temps.contains i.lvalue.id then s else match look with
        | .loadProperty x name => s.visit E (property E temps x name i.loc)
        | .store k x y =>
          let s := use s y
          declare (if k = .reassign then s.reassign E x else s) x
        | .declare _ x => declare s x
        | .declareContext k x => if k matches .hoistedConst | .hoistedLet | .hoistedFunction then s else declare s x
        | .pattern k _ parts x => parts.foldl (fun s p => declare (if k = .reassign then s.reassign E p.place else s) p.place) (use s x)
        | .storeContext k x _ => (E.reads i).foldl use (if !s.declared.contains x.decl || k != .reassign then declare s x else s)
        | _ => (E.reads i).foldl use s
    if b.last.variables.any fun x => chains.tests.contains x.id then s else b.last.variables.foldl use s

end Needs

open Needs in
/-- The same graph, where each scope says what it depends on, what it gives, and which variables of others it writes. `reactive` are the variables that can have another value next time. -/
def propagateScopeDependenciesHIR {Op Ask : Type} (config : Config) (C : Context Op Ask) (types : Types) (inners : Inners Op Ask) (scopes : Scopes) (reactive : TreeSet Nat) (f : Graph.Function Op Ask) :
    Graph.Function Op Ask :=
  let E : Env Op Ask := { config, context := C, types, inners, scopes, reactive }
  let temps := temporaries E (usedOutside E f) f none {}
  let chains := ((chains E 0 f).run {}).2
  let called := ((called E f).run {}).1
  let params : TreeSet Nat := if f.kind matches .component | .hook then .ofList ((f.params.filter (!·.rest)).map (·.place.id)) else {}
  let safe := objects E temps chains called params none 0 f
  let first : TreeMap Nat Nat := f.blocks.foldl (init := {}) fun m b => match b.last with
    | .scope s b _ => m.insert s.id b
    | _ => m
  let start : Collected Ask := f.params.foldl (fun s p => s.declare false 0 p.place) {}
  let s := collect E (chains.read.foldl (fun m x d => m.insert x d) temps) chains (edges f) false f start
  let needs : TreeMap Nat (List Dependency) := s.needs.foldl (init := {}) fun m (c, ds) =>
    let found := (smallest ((first[c]?.bind (safe[·]?)).getD {}) ds).foldl (init := ([] : List Dependency)) fun ds d =>
      if ds.any fun e => e.place.decl = d.place.decl && e.path.map (fun p => (p.property, p.optional)) = d.path.map fun p => (p.property, p.optional) then ds else ds ++ [d]
    m.insert c found
  let fill (c : Scope Ask) : Scope Ask := { c with dependencies := needs.getD c.id [], declarations := s.declarations.getD c.id [], reassignments := s.reassignments.getD c.id [] }
  { f with blocks := f.blocks.map fun b => match b.last with
      | .scope c first after => { b with last := .scope (fill c) first after }
      | .prunedScope c first after => { b with last := .prunedScope (fill c) first after }
      | _ => b }

end ReactCompiler.Choose
