import ReactCompiler.Code.Compile

/-!
# Names

In a bundle the same short name stands for many variables. `unique` gives each variable a name of its own, and `giveBack` gives the variables their old names again. Between the two, who looks for the
uses of a variable has to look at its name only. The names that are declared at the top of the program stay, and so do those that are declared nowhere.
-/

namespace ReactCompiler.Direct

open Facts.Syntax
open Std (HashMap HashSet)
open Code.Scopes (boundIn boundInAll lexical varNames)

structure Names where
  /-- All names that the program has. -/
  taken : HashSet String
  /-- How many new names were made of this one. -/
  count : HashMap String Nat := {}
  /-- What a new name was before. -/
  original : HashMap String String := {}

/-- A new name for another variable with the name `x`. -/
partial def Names.fresh (x : String) : StateM Names String := do
  let n := ((← get).count[x]?).getD 0
  let y := s!"{x}${n}"
  modify fun s => { s with count := s.count.insert x (n + 1) }
  if (← get).taken.contains y then fresh x
  else modify fun s => { s with original := s.original.insert y x }; return y

/-- Gives each variable that isn't declared at the top a new name. `now` has those of the variables around a place. -/
partial def ownVisit (now : HashMap String String) : Visit (StateM Names) where
  expr
    | .name x => return .name (look x)
    | .func f => do
      let now ← declare now f.name.toList
      return .func { ← func now f with name := f.name.map fun x => (now[x]?).getD x }
    | .class_ c => do .class_ <$> class_ (← declare now c.name.toList) c
    | .object ps => .object <$> ps.mapM fun
      | .method k kind f => return .method (← (ownVisit now).key k) kind (← func now f)
      | p => (ownVisit now).property p
    | e => (ownVisit now).inExpr e
  stmt s := match s with
    | .func f => return .func { ← func now f with name := f.name.map look }
    | .class_ c => .class_ <$> class_ now c
    | .for_ (some (.decl kind ds)) .. => do (ownVisit (← ofLoop kind (boundInAll ds))).inStmt s
    | .forIn (.decl kind p _) .. | .forOf _ (.decl kind p _) .. => do (ownVisit (← ofLoop kind (boundIn p))).inStmt s
    | .switch e cases => do
      let e ← (ownVisit now).expr e
      let v := ownVisit (← declare now ((lexical (cases.flatMap (·.body))).map (·.1)))
      return .switch e (← cases.mapM fun c => return ⟨← maybe v.expr c.test, ← c.body.mapM v.stmt⟩)
    | .try_ body handler finalizer => do
      let body ← (ownVisit now).stmts body
      let handler ← handler.mapM fun h => do
        let v := ownVisit (← declare now (h.param.elim [] boundIn))
        return ⟨← v.patternMaybe h.param, ← v.stmts h.body⟩
      return .try_ body handler (← finalizer.mapM (ownVisit now).stmts)
    | s => (ownVisit now).inStmt s
  stmts ss := do ss.mapM (ownVisit (← declare now ((lexical ss).map (·.1)))).stmt
  target
    | .name x => return .name (look x)
    | e => (ownVisit now).inExpr e
where
  look (x : String) : String := (now[x]?).getD x
  declare (now : HashMap String String) (xs : List String) : StateM Names (HashMap String String) :=
    xs.eraseDups.foldlM (fun now x => return now.insert x (← Names.fresh x)) now
  ofLoop (kind : DeclKind) (xs : List String) : StateM Names (HashMap String String) := if kind == .var then return now else declare now xs
  func (now : HashMap String String) (f : Func) : StateM Names Func := do
    let params := boundInAll f.params ++ f.rest.elim [] boundIn
    let outer ← declare now params
    -- a `var` or a function with the name of a parameter is that variable, and what the body declares isn't there for the parameters
    let inner ← declare outer (((lexical f.body).map (·.1) ++ f.body.flatMap varNames).filter (!params.contains ·))
    return { f with params := ← (ownVisit outer).slots f.params, rest := ← (ownVisit outer).patternMaybe f.rest, body := ← f.body.mapM (ownVisit inner).stmt }
  class_ (now : HashMap String String) (c : Class) : StateM Names Class := do
    let v := ownVisit now
    return { c with
      name := c.name.map fun x => (now[x]?).getD x
      extends_ := ← maybe v.expr c.extends_
      elements := ← c.elements.mapM fun
        | .method s k kind f => return .method s (← v.key k) kind (← func now f)
        | .block body => do return .block (← (ownVisit (← declare now (body.flatMap varNames))).stmts body)
        | e => v.element e }

/-- Writes another name for each name, wherever it is. -/
partial def namesVisit (to : String → String) : Visit Id where
  expr
    | .name x => .name (to x)
    | .func f => .func { (namesVisit to).func f with name := f.name.map to }
    | .class_ c => .class_ { (namesVisit to).class_ c with name := c.name.map to }
    | e => (namesVisit to).inExpr e
  stmt
    | .func f => .func { (namesVisit to).func f with name := f.name.map to }
    | .class_ c => .class_ { (namesVisit to).class_ c with name := c.name.map to }
    | s => (namesVisit to).inStmt s
  stmts ss := ss.map (namesVisit to).stmt
  target
    | .name x => .name (to x)
    | e => (namesVisit to).inExpr e

/-- The program with a name of its own for each variable, and what these names were before. -/
def unique (ss : Script) : Script × Names := (ss.mapM (ownVisit {}).stmt).run { taken := Code.namesIn ss }

/-- The variables have their old names again, but for those in `others`. What came new into the program must not have a name that the program had (`Names.taken`). -/
def giveBack (names : Names) (ss : Script) (others : HashSet String := {}) : Script :=
  ss.map (namesVisit fun x => if others.contains x then x else (names.original[x]?).getD x).stmt

/-- The function with other names for those of its variables that have one of the names in `used`. A declaration keeps its own name. -/
def apart (used : HashSet String) (isDeclaration : Bool) (f : Func) : Func :=
  let ss : Script := [if isDeclaration then .func f else .expr (.func f)]
  let (own, names) := (ss.mapM (ownVisit {}).stmt).run { taken := (Code.namesIn ss).union used }
  match giveBack names own (.ofList ((names.original.toList.filter (used.contains ·.2)).map (·.1))) with
  | [.func f] | [.expr (.func f)] => f
  | _ => f

end ReactCompiler.Direct
