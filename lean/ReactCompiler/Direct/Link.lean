import ReactCompiler.Direct.Names

/-!
# What nobody uses

A bundler leaves out what a module exports and nobody uses. Two things here do the same for a page that is one script already: `link` gives the declarations of `direct/index.js` that the page needs,
with names that the page doesn't have, and `prune` leaves out what only React has used, like the helpers of a bundler.
-/

namespace ReactCompiler.Direct

open Facts.Syntax
open Std (HashMap HashSet)
open Code.Scopes (boundInAll)

/-- A declaration, or another statement. -/
structure Piece where
  stmt : Stmt
  declares : List String := []
  /-- Whether it can go when nobody uses what it declares. -/
  canGo : Bool := false
  /-- A statement such as `channel.port1.onmessage = …` can go with `channel`. -/
  of : Option String := none

/-- The statements that are needed. -/
def neededOf (pieces : List Piece) (used : List String) : HashSet String × List Piece :=
  let all := pieces.toArray.map fun p => (p, Code.namesIn [p.stmt])
  -- who declares a name, and the statements that come with it
  let by_ : HashMap String (List Nat) := all.zipIdx.foldl (init := {}) fun m ((p, _), i) => (p.declares ++ p.of.toList).foldl (fun m x => m.insert x (i :: (m[x]?).getD [])) m
  let rec go : Nat → List String → HashSet String → HashSet String
    | 0, _, done | _, [], done => done
    | n + 1, x :: todo, done =>
      let more := ((by_[x]?).getD []).flatMap fun i => ((all[i]?).map fun (_, xs) => xs.toList.filter (!done.contains ·)).getD []
      go n (more.eraseDups ++ todo) (done.insertMany more)
  let first := used ++ (all.toList.filter fun (p, _) => !p.canGo && p.of.isNone).flatMap fun (_, xs) => xs.toList
  let needed := go (all.foldl (fun n (_, xs) => n + xs.size) first.length) first.eraseDups (.ofList first)
  (needed, pieces.filter fun p => match p.of with | some x => needed.contains x | none => !p.canGo || p.declares.any needed.contains)

/-- One declaration in the place of several ones. -/
def joined : List Stmt → List Stmt
  | .decl k ds :: .decl k' ds' :: ss => if k == k' then joined (.decl k (ds ++ ds') :: ss) else .decl k ds :: joined (.decl k' ds' :: ss)
  | s :: ss => s :: joined ss
  | [] => []
termination_by ss => ss.length

/-! ## The parts of `direct/index.js` -/

/-- The name that a place is reached from. -/
def rootOf? : Expr → Option String
  | .name x => some x
  | .member e _ _ => rootOf? e
  | _ => none

def piecesOf : Stmt → List Piece
  | .exportDecl s => piecesOf s
  | .decl kind ds => ds.map fun d => { stmt := .decl kind [d], declares := boundInAll [d], canGo := true }
  | .func f => [{ stmt := .func f, declares := f.name.toList, canGo := true }]
  | .class_ c => [{ stmt := .class_ c, declares := c.name.toList, canGo := true }]
  | s@(.expr (.assign _ (.target t) _)) => [{ stmt := s, of := rootOf? t }]
  | s => [{ stmt := s }]

structure Linked where
  stmts : List Stmt
  /-- The names that it expects to be there, like `Map`. -/
  globals : HashSet String

/-- The declarations that the page needs for `imports`: what it takes from the module `runtime`, each with its name in the page. `taken` are the names that the page has. -/
def link (runtime : Script) (taken : HashSet String) (imports : List (String × String)) : Linked :=
  let (own, names) := unique runtime
  let (_, kept) := neededOf (own.flatMap piecesOf) (imports.map (·.1))
  let inUse := (taken.union names.taken).union (.ofList (imports.map (·.2)))
  let fresh (x : String) : String := if taken.contains x then ((List.range 1000).map fun i => s!"{x}_{i}").find? (!inUse.contains ·) |>.getD x else x
  -- what the page has under two names has the first one here
  let given : HashMap String String := .ofList imports.reverse
  let tops : HashMap String String := .ofList ((kept.flatMap (·.declares)).map fun x => (x, (given[x]?).getD (fresh x)))
  let to (x : String) : String := (tops[x]?).getD ((names.original[x]?).getD x)
  let others := imports.filterMap fun (x, y) => match given[x]? with
    | some z => if z == y then none else some (.decl .const [.slot (.target (.name y)) (some (.name z))])
    | none => none
  let stmts := kept.map (·.stmt)
  { stmts := joined (stmts.map (namesVisit to).stmt ++ others), globals := (Code.namesIn stmts).filter fun x => !tops.contains x && !names.original.contains x }

/-! ## What the page has too much -/

/-- Whether nothing happens when this is evaluated, as far as one can see. -/
partial def isQuiet : Expr → Bool
  | .name _ | .this | .null | .bool _ | .num _ | .big _ | .str _ | .regex _ | .func _ => true
  | .template _ es | .seq es => es.all isQuiet
  | .array is => is.all fun | .expr e => isQuiet e | .hole => true | .spread _ => false
  | .object ps => ps.all fun | .value (.name _) e => isQuiet e | .method (.name _) _ _ => true | _ => false
  | .unary op e => op != .delete && isQuiet e
  | .binary _ a b => isQuiet a && isQuiet b
  | .cond a b c => isQuiet a && isQuiet b && isQuiet c
  | .member e _ (.name _) => isQuiet e
  | _ => false

def piecesOfPage (ss : List Stmt) : List Piece := ss.flatMap fun
  | .decl kind ds => ds.map fun d => { stmt := .decl kind [d], declares := boundInAll [d], canGo := match d with | .slot (.target (.name _)) e => e.all isQuiet | _ => false }
  | .func f => [{ stmt := .func f, declares := f.name.toList, canGo := true }]
  | .empty => []
  | s => [{ stmt := s, declares := (Code.Scopes.lexical [s]).map (·.1) ++ Code.Scopes.varNames s }]

/-- `after` is what is left of the statements `before`. What nobody uses any more goes, too: the helpers of a bundler, for example. What nobody used before stays. Each variable has a name of its
own. -/
def prune (before after : List Stmt) : List Stmt :=
  let (used, _) := neededOf (piecesOfPage before) []
  let (needed, _) := neededOf (piecesOfPage after) []
  joined <| ((piecesOfPage after).filter fun p => !p.canGo || p.declares.any fun x => needed.contains x || !used.contains x).map (·.stmt)

end ReactCompiler.Direct
