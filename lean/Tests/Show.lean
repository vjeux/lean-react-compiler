import ReactCompiler.Code.Instruction
import ReactCompiler.Flow.Tree

/-!
# A tree as text

For whoever wants to see which instructions are in a block, and why the check says no.
-/

namespace Tests

open ReactCompiler ReactCompiler.Code ReactCompiler.Tree

section
variable (names : Nat → Option String)

def showPlace (x : Place) : String := (match names x.decl with | some n => s!"{n}${x.decl}" | none => s!"${x.decl}") ++ if x.id ≠ x.decl then s!"_{x.id}" else ""

def showAction : Action Op → String
  | .load x => showPlace names x
  | .store k x y => s!"{reprStr k} {showPlace names x} = {showPlace names y}"
  | .declare k x => s!"{reprStr k} {showPlace names x}"
  | .op o xs _ ys => s!"{((reprStr o).replace "\n" " ").replace "ReactCompiler." ""} [{", ".intercalate (xs.map (showPlace names))}]" ++ if ys.isEmpty then "" else s!" → {", ".intercalate (ys.map (showPlace names))}"

mutual
partial def showValue : Value Op Ask → String
  | .action a => showAction names a
  | .logical a l r => s!"({showValue l} {reprStr a} {showValue r})"
  | .conditional _ t y n => s!"({showValue t} ? {showValue y} : {showValue n})"
  | .sequence is v => "(" ++ String.join (is.map fun i => showInstr i ++ "; ") ++ showValue v ++ ")"
  | .optional o _ i v => s!"({showInstr i} {if o then "?." else "."} {showValue v})"
partial def showInstr (i : Instr Op Ask) : String := (i.lvalue.map fun x => showPlace names x ++ " := ").getD "" ++ showValue i.value
end

mutual
partial def showStmt (pad : String) : Stmt Op Ask → List String
  | .instr i => [s!"{pad}[{i.id}] {showInstr names i}"]
  | .scope s body => scope "block" s body
  | .prunedScope s body => scope "given up" s body
  | .terminal t l n _ => [s!"{pad}[{n}] {(l.map fun l => s!"{l.id}: ").getD ""}" ++ (terminal t).1] ++ (terminal t).2
where
  scope (what : String) (s : Scope Ask) (body : List (Stmt Op Ask)) : List String :=
    let dep (d : Dependency) := showPlace names d.place ++ String.join (d.path.map fun p => (if p.optional then "?." else ".") ++ match p.property with | .name n => n | .index n => toString n)
    [s!"{pad}{what} {s.id} reads ({", ".intercalate (s.dependencies.map dep)}) gives ({", ".intercalate (s.declarations.map fun (x, _) => showPlace names x)}) writes ({", ".intercalate (s.reassignments.map (showPlace names))})"] ++ body.flatMap (showStmt (pad ++ "  "))
  block (b : List (Stmt Op Ask)) : List String := b.flatMap (showStmt (pad ++ "  "))
  terminal : Terminal Op Ask → String × List String
    | .break l how => (s!"break {l} {reprStr how}", [])
    | .continue l how => (s!"continue {l} {reprStr how}", [])
    | .return x => (s!"return {showPlace names x}", [])
    | .throw x => (s!"throw {showPlace names x}", [])
    | .switch _ x cs => (s!"switch {showPlace names x}", cs.flatMap fun c => s!"{pad} case {(c.test.map (showPlace names)).getD "default"}" :: block c.body)
    | .doWhile b _ t => (s!"do … while {showValue names t}", block b)
    | .while _ t b => (s!"while {showValue names t}", block b)
    | .for i _ t u b => (s!"for {showValue names i}; {showValue names t}; {(u.map (showValue names)).getD ""}", block b)
    | .forOf i _ t b => (s!"for of {showValue names i}; {showValue names t}", block b)
    | .forIn _ i b => (s!"for in {showValue names i}", block b)
    | .if _ x y n => (s!"if {showPlace names x}", block y ++ match n with | some n => s!"{pad} else" :: block n | none => [])
    | .label b => ("label", block b)
    | .try b x h => (s!"try, catch {(x.map (showPlace names)).getD ""}", block b ++ s!"{pad} catch" :: block h)
end

def showTree (t : Tree.Function Op Ask) : String :=
  "\n".intercalate (s!"function {t.name.getD ""}({", ".intercalate (t.params.map fun p => showPlace names p.place)})" :: t.body.flatMap (showStmt names "  "))

end

end Tests
