import Tests.Blocks

/-!
# What the remembered blocks rest on

`lake exe react-compiler-check needs <directory>` counts, for the blocks that are remembered, what has to be so of the rest of the program. Each of them needs that nobody changes what it made, and that
React calls the component. Here is what some need beside that:

- **looks**: it looks at an object that was there before, such as the props, the state, or a list from elsewhere. Then nobody may change that object.
- **names**: it reads a variable of the module or a global one. Then nobody may write that variable.
- **known**: it calls a method or a function of the language whose kind is known, such as `map`.
- **unknown**: it calls a function of which nothing is known. Then that one has to do nothing that somebody sees, and to give the same for the same.

The count is made by the types and the guide, as the check has them. Nothing is proved of it.
-/

namespace Tests.Needs

open Facts.Syntax
open ReactCompiler ReactCompiler.Code ReactCompiler.Blocks ReactCompiler.Tree

section
variable (p : Passed) (G : Guide Op Ask) (here : Nat)

/-- This variable can have an object that wasn't made in the block. -/
def isOutside (x : Place) : Bool := !p.types.isPrimitive x && !(hasAll G [x]).contains here

/-- Names that always mean the same, unless somebody writes them: declarations of functions and imports, and the built-in objects. -/
def nameOf : Global → String
  | .importDefault .. | .importNamespace .. | .importSpecifier .. => "an import"
  | .moduleLocal _ => "a variable of the module"
  | .global _ => "a global variable"

def ofAction (a : Action Op) : List String := match a with
  | .load _ | .store .. | .declare .. => []
  | .op op args _ _ => match op with
    | .loadGlobal g _ => [s!"names ({nameOf g})"]
    | .jsx .. | .jsxFragment .. | .function .. | .objectMethod .. | .primitive _ | .jsxText _ | .typeCast | .regExp .. => []
    | .call _ | .methodCall _ | .new _ | .taggedTemplate _ =>
      let who := Blocks.called p a
      (if who = "an unknown function" then ["unknown"] else ["known"]) ++ (if args.any (isOutside p G here) then ["looks"] else [])
    | .object ms | .extend ms => if ms.any (· matches .spread ..) && args.any (isOutside p G here) then ["looks"] else []
    | .array is => if is.any (· matches .spread ..) && args.any (isOutside p G here) then ["looks"] else []
    | .unary .typeof | .unary .not | .unary .void => []
    | .binary .same | .binary .notSame => []
    | .binary _ => if args.any (isOutside p G here) then ["looks"] else []
    | _ => if args.any (isOutside p G here) then ["looks"] else []

mutual
partial def ofValue (v : Value Op Ask) : List String := (Choose.instrs v).flatMap (fun i => match i.value with | .action a => ofAction p G here a | _ => []) ++ lastOf v
/-- What gives the value itself, which `Choose.instrs` leaves out. -/
partial def lastOf : Value Op Ask → List String
  | .action a => ofAction p G here a
  | .logical _ l r => lastOf l ++ lastOf r
  | .conditional _ t y n => lastOf t ++ lastOf y ++ lastOf n
  | .sequence _ v => lastOf v
  | .optional _ _ _ r => lastOf r
end

partial def ofStmts (ss : List (Stmt Op Ask)) : List String := ss.flatMap fun
  | .instr i => ofValue p G here i.value
  | .scope _ body | .prunedScope _ body => ofStmts body
  | .terminal t _ _ _ =>
    ((Choose.inside (m := StateM (List String)) (fun v => modify (· ++ ofValue p G here v)) (fun _ => pure ()) (fun b => do modify (· ++ ofStmts b); return b) t).run []).2

end

structure Count where
  blocks : Nat := 0
  /-- For each block all that it needs, in one line. -/
  all : List String := []
  /-- Of each function with blocks the strongest thing that one of them needs. -/
  examples : List (String × String) := []

def count (name : String) (kind : Graph.FunctionKind) (l : Lowered) : StateM Count Unit := do
  let fs := (l.functions.filter (·.1 == l.main) ++ l.functions.filter (·.1 != l.main)).map fun (n, f) => (n, (if n == l.main then { f with kind } else f).markPredecessors)
  let .ok (p, r) := chosen {} (fun d => l.names.lookup d) fs fun p => remember (fun d => (l.names.lookup d).isSome) p.look p.role ((p.trees.lookup l.main).getD { body := [] }) | return
  if !p.mistakes.isEmpty then return
  for (s, body) in stmtsBlocks r.tree.body do
    let needs := ((ofStmts p r.guide s.id body).eraseDups.toArray.qsort (· < ·)).toList
    let line := if needs.isEmpty then "nothing else" else ", ".intercalate needs
    modify fun c => { c with blocks := c.blocks + 1, all := line :: c.all, examples := (line, name) :: c.examples }

def main (dir : String) : IO UInt32 := do
  let mut c : Count := {}
  for f in ← Fixtures.files dir do
    let source ← IO.FS.readFile f
    let .ok m := Fixtures.read source | continue
    let tops := Entry.Outside.of m
    let outside := tops.find
    let lowered (t : Top) : StateM (List (String × Graph.FunctionKind × Lowered)) Func := do
      if Entry.isWanted (Fixtures.mode source) outside t then
        if let .ok l := lower t.func t.isExpr outside then modify ((t.name.getD "", (Entry.kind outside t).getD .other, l) :: ·)
      return t.func
    for (name, kind, l) in ((eachTop lowered m).run []).2.reverse do
      c := ((count s!"{f.fileName.getD ""} {name}" kind l).run c).2
  IO.println s!"{c.blocks} blocks are remembered. All of them need that nobody changes what they made. What they need beside that:"
  let lines := c.all.eraseDups.map fun l => (c.all.count l, l)
  for (n, why) in (lines.toArray.qsort fun x y => x.1 > y.1).toList do
    IO.println s!"  {n}  {why}    ({", ".intercalate (((c.examples.filter (·.1 == why)).take 2).map (·.2))})"
  let has (x l : String) : Bool := (l.splitOn x).length > 1
  let count (q : String → Bool) : Nat := (c.all.filter q).length
  IO.println s!"{count (has "unknown")} call a function of which nothing is known. Of the others {count fun l => !has "unknown" l && has "looks" l} look at an object from elsewhere, {count fun l => !has "unknown" l && !has "looks" l && has "names" l} only read a variable that somebody could write, and {count fun l => !has "unknown" l && !has "looks" l && !has "names" l} do none of this"
  return 0

end Tests.Needs
