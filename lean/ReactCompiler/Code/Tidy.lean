import ReactCompiler.Code.Scopes

/-!
# A shorter text

What `codegen` writes says each thing as the graph has it: a pattern first, then the defaults of its parts, and a parameter that is taken apart in the first line. Here these become one pattern
again, and a variable gets the name back that it has in the source, where that hides nothing. Nobody has to trust this: the text is read again and compared (`Code/Again.lean`).
-/

namespace ReactCompiler.Code.Tidy

open Facts (Source)
open Facts.Syntax
open Std (HashMap HashSet)

/-! ## The names and where they occur -/

/-- The blocks around a place, from the outside to the inside. -/
abbrev Path := List Nat

structure Seen where
  next : Nat := 0
  uses : Array (String × Path) := #[]
  /-- The block that declares a variable. All names are different at first, so that there is one. -/
  region : HashMap String Path := {}

abbrev Look := StateM Seen

def use (path : Path) (x : String) : Look Unit := modify fun s => { s with uses := s.uses.push (x, path) }

def declares (path : Path) (xs : List String) : Look Unit := modify fun s => { s with region := xs.foldl (fun m x => m.insert x path) s.region }

def inner (path : Path) : Look Path := modifyGet fun s => (path ++ [s.next], { s with next := s.next + 1 })

mutual
partial def look (path : Path) : Visit Look where
  expr e := match e with
    | .name x => do use path x; return e
    | .func f => .func <$> lookFunc path f true
    | .object ps => (look path).objectWith (lookFunc path · true) ps
    | e => (look path).inExpr e
  stmt s := lookStmt path s
  stmts ss := do let p ← inner path; ss.mapM (lookStmt p)
  target e := match e with
    | .name x => do use path x; return e
    | e => (look path).inExpr e

partial def lookFunc (path : Path) (f : Func) (isExpr : Bool) : Look Func := do
  let p ← inner path
  if isExpr then f.name.forM (use p)
  declares p (Scopes.boundInAll f.params ++ f.rest.elim [] Scopes.boundIn)
  return { f with params := ← (look p).slots f.params, rest := ← (look p).patternMaybe f.rest, body := ← f.body.mapM (lookStmt p) }

partial def lookStmt (path : Path) (s : Stmt) : Look Stmt := do
  match s with
  | .func f =>
    f.name.forM fun x => do declares path [x]; use path x
    .func <$> lookFunc path f false
  | .decl _ ds => declares path (Scopes.boundInAll ds); (look path).inStmt s
  | .for_ (some (.decl _ ds)) .. => let p ← inner path; declares p (Scopes.boundInAll ds); (look p).inStmt s
  | .forIn (.decl _ q _) .. | .forOf _ (.decl _ q _) .. => let p ← inner path; declares p (Scopes.boundIn q); (look p).inStmt s
  | .try_ body handler final =>
    let handler ← handler.mapM fun h => do
      -- The variable of `catch` and those of its block can't have the same name.
      let p ← inner path
      declares p (h.param.elim [] Scopes.boundIn)
      return { h with param := ← (look p).patternMaybe h.param, body := ← h.body.mapM (lookStmt p) }
    return .try_ (← (look path).stmts body) handler (← final.mapM (look path).stmts)
  | .switch e cases =>
    let e ← (look path).expr e
    -- All cases are one block.
    let p ← inner path
    return .switch e (← cases.mapM fun c => return { c with test := ← c.test.mapM (look p).expr, body := ← c.body.mapM (lookStmt p) })
  | s => (look path).inStmt s
end

mutual
/-- Other names for some variables, and for the functions that are declared. -/
partial def rename (names : HashMap String String) : Visit Id where
  expr e := match e with
    | .name x => .name (names.getD x x)
    | .func f => .func (renameFunc names f)
    | .object ps => .object (ps.map fun
      | .method k kind f => .method ((rename names).key k) kind (renameFunc names f)
      | p => (rename names).property p)
    | e => (rename names).inExpr e
  stmt s := match s with
    | .func f => .func { renameFunc names f with name := f.name.map fun x => names.getD x x }
    | s => (rename names).inStmt s
  stmts ss := ss.map (rename names).stmt
  target e := match e with
    | .name x => .name (names.getD x x)
    | e => (rename names).inExpr e
partial def renameFunc (names : HashMap String String) (f : Func) : Func := (rename names).func f
end

/-- Gives variables their own names back. Two variables can have the same name when none is used where the other one hides it. -/
def restore (originals : HashMap String String) (f : Func) : Func :=
  let (_, seen) := (lookFunc [] f false).run {}
  let wanted := (originals.toList.filter fun (y, x) => x != y).mergeSort fun a b => a.1 ≤ b.1
  let names := wanted.foldl (init := ({} : HashMap String String)) fun names (y, x) => match seen.region[y]? with
    | none => names
    | some p =>
      let own := seen.uses.filterMap fun (z, q) => if z == y then some q else none
      let hides := seen.uses.any fun (z, q) => z != y && names.getD z z == x && match seen.region[z]? with
        | none => p.isPrefixOf q
        | some r => r.isPrefixOf p && p.isPrefixOf q || p.isPrefixOf r && own.any r.isPrefixOf
      if hides then names else names.insert y x
  renameFunc names f

/-! ## Names of functions -/

/-- `{ x: f }["x"]`, which gives a function its name. -/
def named? : Expr → Option (String × Expr)
  | .member (.object [.value _ (.func f)]) false (.computed (.str x)) => some (Source.toText x, .func f)
  | _ => none

/-- A function in a place where it gets the name `x` by itself. -/
def unwrap (x : String) (e : Expr) : Expr := match named? e with
  | some (y, f) => if x == y then f else e
  | none => e

mutual
partial def unwraps (_ : Unit) : Visit Id where
  expr e := match e with
    | .func f => .func (unwrapFunc f)
    | .assign op (.target (.name x)) e => .assign op (.target (.name x)) ((unwraps ()).expr (unwrap x e))
    | .object ps => .object (ps.map fun
      | .value (.name x) e => .value (.name x) ((unwraps ()).expr (unwrap x e))
      | .method k kind f => .method ((unwraps ()).key k) kind (unwrapFunc f)
      | p => (unwraps ()).property p)
    | e => (unwraps ()).inExpr e
  stmt s := match s with
    | .func f => .func (unwrapFunc f)
    | .decl kind ds => .decl kind (ds.map unwrapSlot)
    | s => (unwraps ()).inStmt s
  stmts ss := ss.map (unwraps ()).stmt
  target e := match e with
    | .name x => .name x
    | e => (unwraps ()).inExpr e
partial def unwrapFunc (f : Func) : Func := { f with params := f.params.map unwrapSlot, rest := f.rest.map unwrapPattern, body := f.body.map (unwraps ()).stmt }
partial def unwrapSlot : Slot → Slot
  | .slot p init => .slot (unwrapPattern p) (unwrapInit p init)
  | .hole => .hole
/-- A default gets the name of the variable that it is for. -/
partial def unwrapInit (p : Pattern) (init : Option Expr) : Option Expr := init.map fun e => (unwraps ()).expr (match p with | .target (.name x) => unwrap x e | _ => e)
partial def unwrapPattern : Pattern → Pattern
  | .target (.name x) => .target (.name x)
  | .target e => .target ((unwraps ()).inExpr e)
  | .object ps rest => .object (ps.map fun | .mk k p init => .mk ((unwraps ()).key k) (unwrapPattern p) (unwrapInit p init)) (rest.map unwrapPattern)
  | .array ps rest => .array (ps.map unwrapSlot) (rest.map unwrapPattern)
end

/-! ## Patterns -/

/-- `x === void 0 ? d : x` -/
def default? : Expr → Option (String × Expr)
  | .cond (.binary .same (.name x) (.unary .void (.num _))) d (.name y) => if x == y then some (x, d) else none
  | _ => none

/-- Whether nobody can tell when it's evaluated. What is wrong here makes the text one that says something else, and then the longer one is taken. -/
partial def isStill : Expr → Bool
  | .name _ | .null | .bool _ | .num _ | .str _ | .func _ | .template _ [] | .unary .minus (.num _) | .unary .void (.num _) => true
  | .unary .not e => isStill e
  | .array is => is.all fun | .hole => true | .expr e => isStill e | .spread _ => false
  | .object ps => ps.all fun | .value (.name _) e => isStill e | .method (.name _) .method _ => true | _ => false
  | _ => false

mutual
/-- Puts a pattern with its default in the place of the variable `x`. `isLast` says whether `x` is the last part of the whole. -/
partial def placed (x : String) (q : Pattern) (init : Option Expr) (isLast : Bool) : Pattern → Option Pattern
  | .object ps rest => (inParts ps).map (.object · rest)
  | .array ps rest => (inSlots ps).map (.array · rest)
  | .target _ => none
where
  fits (later : Bool) : Bool := (!later && isLast) || init.all isStill
  inParts : List PatternProperty → Option (List PatternProperty)
    | [] => none
    | .mk k (.target (.name y)) none :: ps => if x == y then if fits !ps.isEmpty then some (.mk k q init :: ps) else none else (inParts ps).map (.mk k (.target (.name y)) none :: ·)
    | .mk k p i :: ps => match placed x q init (isLast && ps.isEmpty) p with
      | some p => some (.mk k p i :: ps)
      | none => (inParts ps).map (.mk k p i :: ·)
  inSlots : List Slot → Option (List Slot)
    | [] => none
    | .slot (.target (.name y)) none :: ps => if x == y then if fits !ps.isEmpty then some (.slot q init :: ps) else none else (inSlots ps).map (.slot (.target (.name y)) none :: ·)
    | .slot p i :: ps => match placed x q init (isLast && ps.isEmpty) p with
      | some p => some (.slot p i :: ps)
      | none => (inSlots ps).map (.slot p i :: ·)
    | .hole :: ps => (inSlots ps).map (.hole :: ·)
end

/-- How often each name occurs. -/
def occurrences (f : Func) : HashMap String Nat := ((lookFunc [] f false).run {}).2.uses.foldl (fun m (x, _) => m.insert x (m.getD x 0 + 1)) {}

section
variable (count : HashMap String Nat)

/-- A declaration that only takes apart one variable of a pattern, which nobody else uses: that variable, the pattern in its place, and the default. -/
def part? : Stmt → Option (String × DeclKind × Pattern × Option Expr)
  | .decl kind [.slot q (some e)] => match default? e, e with
    | some (x, d), _ => if count.getD x 0 == 3 then some (x, kind, q, some d) else none
    | none, .name x => if count.getD x 0 == 2 && !(q matches .target _) then some (x, kind, q, none) else none
    | _, _ => none
  | _ => none

/-- The declarations after a pattern go into it. -/
partial def absorb (kind : DeclKind) (p : Pattern) : List Stmt → DeclKind × Pattern × List Stmt
  | s :: ss => match part? count s with
    | some (x, kind', q, init) => match placed x q init true p with
      | some p => absorb (if kind == .const && kind' == .const then .const else .let_) p ss
      | none => (kind, p, s :: ss)
    | none => (kind, p, s :: ss)
  | [] => (kind, p, [])

partial def patterns : List Stmt → List Stmt
  | .decl kind [.slot p (some e)] :: ss => match p with
    | .target _ => .decl kind [.slot p (some e)] :: patterns ss
    | p => let (kind, p, ss) := absorb count kind p ss; .decl kind [.slot p (some e)] :: patterns ss
  | s :: ss => s :: patterns ss
  | [] => []

/-- Parameters that the first statements take apart. -/
partial def params : List Slot → List Stmt → List Slot × List Stmt
  | .slot (.target (.name x)) init :: ps, s :: ss => match part? count s, init with
    -- A parameter that has to have a default has one in both forms (`length`).
    | some (y, kind, q, some d), some (.unary .void (.num _)) => if x == y then go kind q (some d) ps ss else keep x init ps (s :: ss)
    | some (y, kind, q, none), none => if x == y && !(q matches .target _) then go kind q none ps ss else keep x init ps (s :: ss)
    | _, _ => keep x init ps (s :: ss)
  | ps, ss => (ps, ss)
where
  keep (x : String) (init : Option Expr) (ps : List Slot) (ss : List Stmt) : List Slot × List Stmt :=
    let (ps, ss) := params ps ss; (.slot (.target (.name x)) init :: ps, ss)
  go (kind : DeclKind) (q : Pattern) (init : Option Expr) (ps : List Slot) (ss : List Stmt) : List Slot × List Stmt :=
    let (_, q, ss) := absorb count kind q ss
    let (ps, ss) := params ps ss
    (.slot q init :: ps, ss)

mutual
partial def shorten (_ : Unit) : Visit Id where
  expr e := match e with
    | .func f => .func (shortenFunc f)
    | .object ps => .object (ps.map fun
      | .method k kind f => .method ((shorten ()).key k) kind (shortenFunc f)
      | p => (shorten ()).property p)
    | e => (shorten ()).inExpr e
  stmt s := match s with
    | .func f => .func (shortenFunc f)
    | s => (shorten ()).inStmt s
  stmts ss := patterns count (ss.map (shorten ()).stmt)
  target e := match e with
    | .name x => .name x
    | e => (shorten ()).inExpr e
partial def shortenFunc (f : Func) : Func :=
  let body := patterns count (f.body.map (shorten ()).stmt)
  -- A function that says "use strict" itself can't have a pattern as a parameter.
  if body.any fun | .directive _ => true | _ => false then { f with body }
  else let (ps, body) := params count f.params body; { f with params := ps, body }
end
end

/-! ## What a block gives -/

/-- `const t = $[1]; const x = t;` is `const x = $[1];`. Says which names have become which. -/
partial def join (count : HashMap String Nat) : List Stmt → StateM (List (String × String)) (List Stmt)
  | .decl .const [.slot (.target (.name t)) (some (.member (.name d) false (.computed (.num i))))] :: .decl .const [.slot (.target (.name x)) (some (.name t'))] :: ss => do
    let e : Expr := .member (.name d) false (.computed (.num i))
    if t == t' && count.getD t 0 == 2 then
      modify ((t, x) :: ·)
      return .decl .const [.slot (.target (.name x)) (some e)] :: (← join count ss)
    else return .decl .const [.slot (.target (.name t)) (some e)] :: (← join count (.decl .const [.slot (.target (.name x)) (some (.name t'))] :: ss))
  | s :: ss => return s :: (← join count ss)
  | [] => return []

partial def joinVisit (count : HashMap String Nat) : Visit (StateM (List (String × String))) where
  expr e := (joinVisit count).inExpr e
  stmt s := (joinVisit count).inStmt s
  stmts ss := do join count (← ss.mapM (joinVisit count).stmt)
  target e := match e with
    | .name x => return .name x
    | e => (joinVisit count).inExpr e

/-- `originals` has the name in the source for each name here, and `like` a name that one should be like: what a block gives is called the same within it. -/
def run (originals like : HashMap String String) (f : Func) : Func :=
  let f := shortenFunc (occurrences f) f
  let count := occurrences f
  let ((body : List Stmt), joined) := (do join count (← f.body.mapM (joinVisit count).stmt) : StateM _ _).run []
  let originals := like.fold (init := originals) fun m y n =>
    let x := match joined.lookup y with
      | some x => originals.getD x x
      | none => originals.getD n n
    (m.insert y x).insert n x
  unwrapFunc (restore originals { f with body })

end ReactCompiler.Code.Tidy
