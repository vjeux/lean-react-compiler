import Facts.Syntax.Tree

/-!
# A block that is remembered, as text

A function that remembers something asks React for its cache in its first line. Before a block it looks whether what the block depends on is the same as when the cache was written. If not,
the block runs, and writes what it depends on and what it gives. What comes after the block takes that from the cache.

```
import { c as _c } from "react/compiler-runtime";

const $ = _c(3);
if ($[1] === $[0] || _changed($[1], a)) {
  const box = [a];
  $[1] = a;
  $[2] = box;
}
const box = $[2];

function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
```

- `$[0]` is never written. In a new cache all places have the same in them, and so the first test says whether the block has never run.
- `===` takes `0` and `-0` for the same, but a program can tell them apart.

`codegen` writes this and `lower` reads it again. Where a block has given its objects to a region that isn't remembered, the function that is checked has marks around that region, which
the text doesn't have (`strip`).
-/

namespace ReactCompiler.Code.Memo

open Facts.Syntax

/-! ## Marks -/

/-- The beginning and the end of a region that was given up. No function of a module has such a statement. -/
def mark (begins : Bool) (k : Nat) : Stmt := .exportNames [(if begins then "begin" else "end", toString k)] none []

def mark? : Stmt → Option (Bool × Nat)
  | .exportNames [(x, k)] none [] => k.toNat?.map (x == "begin", ·)
  | _ => none

partial def stripVisit (_ : Unit) : Visit Id where
  expr e := (stripVisit ()).inExpr e
  stmt s := (stripVisit ()).inStmt s
  stmts ss := (ss.filter (mark? · |>.isNone)).map (stripVisit ()).stmt
  target e := match e with
    | .name x => .name x
    | e => (stripVisit ()).inExpr e

/-- The function without the marks. -/
def strip (f : Func) : Func := { f with body := (f.body.filter (mark? · |>.isNone)).map (stripVisit ()).stmt }

/-! ## What a module has for it -/

/-- The names of two functions. -/
structure Tools where
  /-- It asks React for a cache. -/
  cache : String
  /-- It says whether two values can be told apart. -/
  changed : String
deriving Inhabited

/-- Where the first one comes from. -/
def module_ : String := "react/compiler-runtime"

def Tools.import_ (t : Tools) : Stmt := .importFrom { default_ := none, all := none, some_ := some [("c", t.cache)] } module_ []

/-- The second one. It's a declaration, so that it's there before the module runs. -/
def Tools.declaration (t : Tools) : Stmt :=
  let inverse (x : String) : Expr := .binary .div (.num 1) (.name x)
  let itself (x : String) : Expr := .binary .same (.name x) (.name x)
  let other : Expr := .cond (.binary .notSame (.name "a") (.name "b")) (.binary .or (itself "a") (itself "b")) (.binary .and (.binary .same (.name "a") (.num 0)) (.binary .notSame (inverse "a") (inverse "b")))
  .func { name := some t.changed, arrow := false, async := false, generator := false, params := ["a", "b"].map fun x => .slot (.target (.name x)) none, rest := none, body := [.return_ (some other)] }

/-! ## A block -/

/-- A block that is remembered. -/
structure Block where
  /-- Its first place in the cache. It has one for each dependency, and then one for each variable that it gives. -/
  first : Nat
  dependencies : List String
  /-- The variables that it gives, by their names within it, and the names that they have after it. One that is declared before the block has no other name. -/
  gives : List (String × Option String)
  body : List Stmt

def Block.size (b : Block) : Nat := b.dependencies.length + b.gives.length

/-- `$[i]` -/
def place (cache : String) (i : Nat) : Expr := .member (.name cache) false (.computed (.num (Float.ofNat i)))

def write (cache : String) (i : Nat) (x : String) : Stmt := .expr (.assign none (.target (place cache i)) (.name x))

/-- Whether the block has to run. -/
def Block.test (t : Tools) (cache : String) (b : Block) : Expr :=
  b.dependencies.zipIdx.foldl (init := .binary .same (place cache b.first) (place cache 0)) fun e (x, i) =>
    .binary .or e (.call (.name t.changed) false [.expr (place cache (b.first + i)), .expr (.name x)])

def Block.print (t : Tools) (cache : String) (b : Block) : List Stmt :=
  let given := b.first + b.dependencies.length
  let writes := (b.dependencies ++ b.gives.map (·.1)).zipIdx.map fun (x, i) => write cache (b.first + i) x
  let reads := b.gives.zipIdx.map fun ((x, outer), i) => match outer with
    | some y => Stmt.decl .const [.slot (.target (.name y)) (some (place cache (given + i)))]
    | none => .expr (.assign none (.target (.name x)) (place cache (given + i)))
  .if_ (b.test t cache) (.block (b.body ++ writes)) none :: reads

def index? (cache : String) : Expr → Option Nat
  | .member (.name d) false (.computed (.num i)) => if d == cache then some i.toUInt64.toNat else none
  | _ => none

/-- A block at the start of some statements, and what comes after it. What is found is written down again, and has to be the same. -/
def Block.read? (t : Tools) (cache : String) : List Stmt → Option (Block × List Stmt)
  | .if_ test (.block ss) none :: rest => do
    let written : Stmt → Option (Nat × String) := fun
      | .expr (.assign none (.target p) (.name x)) => (index? cache p).map (·, x)
      | _ => none
    let writes := ((ss.reverse.map written).takeWhile (·.isSome)).filterMap id |>.reverse
    let (first, _) ← writes.head?
    let rec others : Expr → List String
      | .binary .or e (.call _ _ [_, .expr (.name x)]) => others e ++ [x]
      | _ => []
    let dependencies := others test
    let gives := (writes.drop dependencies.length).zip (rest.map some ++ List.replicate writes.length none) |>.map fun ((_, x), s) => match s with
      | some (.decl .const [.slot (.target (.name y)) _]) => (x, some y)
      | _ => (x, none)
    let b : Block := { first, dependencies, gives, body := ss.take (ss.length - writes.length) }
    guard (b.print t cache == .if_ test (.block ss) none :: rest.take gives.length)
    return (b, rest.drop gives.length)
  | _ => none

/-! ## The cache -/

/-- `const $ = _c(n);` -/
def Tools.ask (t : Tools) (cache : String) (n : Nat) : Stmt := .decl .const [.slot (.target (.name cache)) (some (.call (.name t.cache) false [.expr (.num (Float.ofNat n))]))]

/-- The name of the cache and its size. -/
def Tools.asked? (t : Tools) (s : Stmt) : Option (String × Nat) := match s with
  | .decl .const [.slot (.target (.name cache)) (some (.call _ false [.expr (.num n)]))] =>
    let n := n.toUInt64.toNat
    if t.ask cache n == s then some (cache, n) else none
  | _ => none

end ReactCompiler.Code.Memo
