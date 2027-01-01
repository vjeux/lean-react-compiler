import Tests.Runs

/-!
# Random components

What `ReactCompiler.Code.Compiled.safe` says of a component is tried here. A component is made by chance that keeps the Rules of React, and is rendered several times with other props, with and
without a cache. It has to show the same, its effects have to run as often, and its handlers have to do the same.

So the components here only change what they have made themselves in this render, and nothing any more that went into JSX or to a hook. They call hooks at the top, and never ask whether two objects
are the same one. All else that a component can do is there: closures, lists, destructuring, loops, an early `return`, `try`, state, effects, and hooks and components of its own.

`lean/Tests/Random.lean` is for functions that do what they want.
-/

namespace Tests.Components

open Facts.Syntax
open ReactCompiler ReactCompiler.Code

/-! ## Chance -/

/-- What a variable has. `thing` is an object with a number `n`, a text `s`, and maybe more. -/
inductive Ty where
  | num | str | bool | nums | thing | things | element
  /-- A function from a number to a number. -/
  | fn
  /-- What `useState` gives to write a number. -/
  | setter
  /-- What `useRef` gives. -/
  | ref
  /-- What is left of a `thing`. -/
  | rest
  /-- An iterator over numbers, or over characters. Who asks it changes it. -/
  | iter | chars
  /-- `/a/g`, which knows where it stopped. -/
  | pattern
  /-- A handler for an event. -/
  | click
deriving BEq, Repr, Inhabited

def Ty.isObject : Ty → Bool
  | .num | .str | .bool | .setter | .ref => false
  | _ => true

structure Var where
  name : String
  ty : Ty
  /-- Whether it's written with `let`. -/
  isLet : Bool := false
  /-- Objects that can be the same one, or in one another, have the same number. -/
  group : Nat := 0
deriving Inhabited

structure State where
  seed : UInt64
  next : Nat := 0
  vars : List Var := []
  /-- The objects that nobody may change any more. -/
  frozen : List Nat := [0]

abbrev Gen := StateM State

instance {α : Type} [Inhabited α] : Inhabited (Gen α) := ⟨pure default⟩

/-- A number below `n` (xorshift64*). -/
def below (n : Nat) : Gen Nat := do
  let s := (← get).seed
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  modify fun t => { t with seed := s }
  return ((s * 2685821657736338717) >>> 11).toNat % (max n 1)

def chance (percent : Nat) : Gen Bool := return (← below 100) < percent

def one {α : Type} [Inhabited α] (xs : List α) : Gen α := return xs[← below xs.length]!

/-- One of these, each as often as its number says. -/
def pick {α : Type} [Inhabited α] (xs : List (Nat × Gen α)) : Gen α := do
  let mut n ← below (xs.map (·.1)).sum
  for (w, g) in xs do
    if n < w then return ← g
    n := n - w
  return default

def many {α : Type} (least most : Nat) (g : Gen α) : Gen (List α) := do (List.range (least + (← below (most - least + 1)))).mapM fun _ => g

def fresh (x : String) : Gen String := modifyGet fun s => (s!"{x}{s.next}", { s with next := s.next + 1 })

def newGroup : Gen Nat := modifyGet fun s => (s.next + 1, { s with next := s.next + 1 })

/-- These objects are in one another now. All of them have the number that comes out: 0 when one comes from outside. -/
def join (g : Nat) (gs : List Nat) : Gen Nat := do
  let g := if gs.contains 0 then 0 else g
  let to (h : Nat) : Nat := if gs.contains h then g else h
  modify fun s => { s with vars := s.vars.map (fun v => { v with group := to v.group }), frozen := (s.frozen.map to).eraseDups }
  return g

def freeze (gs : List Nat) : Gen Unit := modify fun s => { s with frozen := (gs ++ s.frozen).eraseDups }

def add (v : Var) : Gen Unit := modify fun s => { s with vars := v :: s.vars }

/-- What is declared in it can't be seen from outside. -/
def block {α : Type} (g : Gen α) : Gen α := do
  let before := (← get).vars
  let x ← g
  -- The groups of the others can be other ones now.
  modify fun s => { s with vars := s.vars.drop (s.vars.length - before.length) }
  return x

def varsOf (t : Ty) : Gen (List Var) := return (← get).vars.filter (·.ty == t)

/-- The variables whose objects can be changed here. -/
def own (t : Ty) : Gen (List Var) := do
  let s ← get
  return s.vars.filter fun v => v.ty == t && !s.frozen.contains v.group

/-! ## Expressions -/

/-- The text of an expression, and the objects that are in its value. -/
abbrev Text := String × List Nat

def plain (s : String) : Text := (s, [])

def variable_ (t : Ty) (otherwise : Gen Text) : Gen Text := do
  match ← varsOf t with
  | [] => otherwise
  | vs => let v ← one vs; return (v.name, if t.isObject then [v.group] else [])

mutual

/-- `n` says how large it can get. -/
partial def expr (t : Ty) (n : Nat) : Gen Text := do
  let m := n - 1
  let of (t : Ty) : Gen String := return (← expr t (n / 2)).1
  let all (ts : List Ty) (f : List String → String) : Gen Text := do
    let es ← ts.mapM fun t => expr t (n / 2)
    return (f (es.map (·.1)), es.flatMap (·.2))
  let value (ts : List Ty) (f : List String → String) : Gen Text := return plain (← all ts f).1
  match t with
  | .num =>
    let literal : Gen Text := return plain (← one ["0", "1", "2", "3", "-0", "10"])
    if n == 0 then return ← variable_ .num literal
    pick [(6, variable_ .num literal), (1, literal), (2, value [.thing] fun | [o] => s!"{o}.n" | _ => ""), (1, value [.nums] fun | [x] => s!"{x}.length" | _ => ""),
      (1, value [.nums, .num] fun | [x, d] => s!"({x}[1] ?? {d})" | _ => ""), (3, do let o ← one ["+", "-", "*"]; value [.num, .num] fun | [a, b] => s!"({a} {o} {b})" | _ => ""),
      (1, value [.bool, .num, .num] fun | [c, a, b] => s!"({c} ? {a} : {b})" | _ => ""), (1, value [.nums] fun | [x] => s!"total({x})" | _ => ""),
      (1, value [.things, .num] fun | [x, d] => s!"({x}[0]?.n ?? {d})" | _ => ""), (1, value [.str] fun | [s] => s!"{s}.length" | _ => ""),
      (2, do match ← varsOf .fn with | [] => literal | fs => return plain s!"{(← one fs).name}({← of .num})"), (1, do let x ← fresh "x"; let b ← inside x .num (of .num); value [.nums] fun | [xs] => s!"{xs}.reduce((a, {x}) => a + {b}, 0)" | _ => ""),
      (1, value [.nums] fun | [x] => s!"Math.max(0, ...{x})" | _ => ""), (2, do match ← varsOf .rest with | [] => literal | rs => return plain s!"Object.keys({(← one rs).name}).length")]
  | .str =>
    let literal : Gen Text := return plain (← one ["\"\"", "\"a\"", "\"b\"", "\"text\""])
    if n == 0 then return ← variable_ .str literal
    pick [(4, variable_ .str literal), (2, literal), (2, value [.thing] fun | [o] => s!"{o}.s" | _ => ""), (2, value [.num] fun | [a] => s!"String({a})" | _ => ""),
      (2, value [.str, .num] fun | [s, a] => s!"`$\{{s}}-$\{{a}}`" | _ => ""), (1, value [.str, .str] fun | [a, b] => s!"({a} + {b})" | _ => ""),
      (1, value [.bool, .str, .str] fun | [c, a, b] => s!"({c} ? {a} : {b})" | _ => ""), (1, value [.str] fun | [a] => s!"{a}.toUpperCase()" | _ => ""), (1, value [.nums] fun | [x] => s!"{x}.join(\"+\")" | _ => "")]
  | .bool =>
    if n == 0 then return ← variable_ .bool (return plain (← one ["true", "false"]))
    pick [(3, variable_ .bool (return plain "true")), (4, do let o ← one ["<", ">", "===", "!==", "<="]; value [.num, .num] fun | [a, b] => s!"({a} {o} {b})" | _ => ""),
      (1, value [.str, .str] fun | [a, b] => s!"({a} === {b})" | _ => ""), (1, value [.bool] fun | [a] => s!"!{a}" | _ => ""), (1, value [.nums, .num] fun | [x, a] => s!"{x}.includes({a})" | _ => ""),
      (1, do let o ← one ["&&", "||"]; value [.bool, .bool] fun | [a, b] => s!"({a} {o} {b})" | _ => ""), (1, value [.things] fun | [x] => s!"({x}.length > 0)" | _ => "")]
  | .nums =>
    let literal : Gen Text := do
      let es : List String ← many 0 3 (of .num)
      return (s!"[{", ".intercalate es}]", [← newGroup])
    if n == 0 then return ← variable_ .nums literal
    let new (ts : List Ty) (f : List String → String) : Gen Text := do
      let e : Text ← value ts f
      return (e.1, [← newGroup])
    pick [(3, variable_ .nums literal), (4, literal), (2, new [.nums, .num] fun | [x, a] => s!"[...{x}, {a}]" | _ => ""), (1, new [.num, .num] fun | [a, b] => s!"pair({a}, {b})" | _ => ""),
      (2, do let x ← fresh "x"; let b ← inside x .num (of .num); new [.nums] fun | [xs] => s!"{xs}.map(({x}) => ({b}))" | _ => ""),
      (1, do let x ← fresh "x"; let b ← inside x .num (of .bool); new [.nums] fun | [xs] => s!"{xs}.filter(({x}) => ({b}))" | _ => ""),
      (1, new [.things] fun | [xs] => s!"{xs}.map((t) => t.n)" | _ => ""), (1, new [.nums, .num] fun | [x, a] => s!"{x}.slice({a})" | _ => ""),
      (1, all [.bool, .nums, .nums] fun | [c, a, b] => s!"({c} ? {a} : {b})" | _ => "")]
  | .thing =>
    let literal : Gen Text := return (s!"\{ n: {← of .num}, s: {← of .str} }", [← newGroup])
    if n == 0 then return ← variable_ .thing literal
    pick [(3, variable_ .thing literal), (3, literal), (1, do let (o, gs) ← expr .thing m; return (s!"\{ ...{o}, n: {← of .num} }", [← newGroup] ++ gs)), (1, do return (s!"make({← of .num}, {← of .str})", [← newGroup])),
      (1, all [.bool, .thing, .thing] fun | [c, a, b] => s!"({c} ? {a} : {b})" | _ => ""), (1, all [.things, .thing] fun | [x, o] => s!"({x}[0] ?? {o})" | _ => "")]
  | .things =>
    let literal : Gen Text := do
      let es : List Text ← many 0 2 (expr .thing (n / 2))
      return (s!"[{", ".intercalate (es.map (·.1))}]", [← newGroup] ++ es.flatMap (·.2))
    if n == 0 then return ← variable_ .things literal
    pick [(4, variable_ .things literal), (3, literal), (2, do let x ← fresh "x"; let b ← inside x .num (of .str); return (s!"{← of .nums}.map(({x}) => (\{ n: {x}, s: {b} }))", [← newGroup])),
      (1, do let (xs, gs) ← expr .things m; return (s!"{xs}.filter((t) => t.n > {← of .num})", [← newGroup] ++ gs)), (1, do let (xs, gs) ← expr .things m; let (o, hs) ← expr .thing m; return (s!"[...{xs}, {o}]", [← newGroup] ++ gs ++ hs))]
  | .element => element n
  | .fn => do let x ← fresh "x"; let b ← inside x .num (of .num); return (s!"(({x}) => ({b}))", ← captured)
  | .iter => do
    let (xs, _) ← expr .nums n
    pick [(3, return (s!"{xs}.values()", [← newGroup])), (1, return (s!"{xs}[Symbol.iterator]()", [← newGroup])), (1, return (s!"new Set({xs}).values()", [← newGroup])), (1, return (s!"counting({← of .num})", [← newGroup]))]
  | .chars => do let (s, _) ← expr .str n; return (s!"{s}[Symbol.iterator]()", [← newGroup])
  | .pattern => return (← one ["/a/g", "/t/g", "/./y"], [← newGroup])
  | .setter | .ref | .rest | .click => return plain "null"

/-- With a parameter of a function. What a function does when it's called is only reading, so it can use all variables. -/
partial def inside {α : Type} (x : String) (t : Ty) (g : Gen α) : Gen α := block do
  add { name := x, ty := t }
  g

/-- What a function can get to: all objects that there are. -/
partial def captured : Gen (List Nat) := return ((← get).vars.filter (·.ty.isObject)).map (·.group) |>.eraseDups

/-- An element. All that goes into it is there for good. -/
partial def element (n : Nat) : Gen Text := do
  let m := n / 2
  let child : Gen Text := do
    let e ← pick [(4, expr .num m), (2, expr .str m), (if n > 1 then 4 else 0, element m), (1, do let (c, _) ← expr .bool m; let (e, gs) ← element m; return (s!"{c} && {e}", gs)),
      (2, do let (xs, _) ← expr .nums m; return plain s!"{xs}.map((x, i) => jsx(\"li\", \{ children: x }, i))"), (1, do let (xs, gs) ← expr .things m; return (s!"{xs}.map((t, i) => jsx(Row, \{ thing: t, more: i }, i))", gs)),
      (1, variable_ .element (return plain "null")), (1, expr .nums m)]
    freeze e.2
    return e
  let title ← if ← chance 30 then some <$> expr .str m else pure none
  let click ← if ← chance 30 then some <$> (do match ← varsOf .click with
      | [] => handler m
      | fs => if ← chance 70 then return (← one fs).name else handler m) else pure none
  let attributes := (title.toList.map fun t => s!"title: {t.1}") ++ click.toList.map fun f => s!"onClick: {f}"
  if (← chance 20) && n > 0 then
    let (o, gs) ← expr .thing m
    freeze gs
    return (s!"jsx(Row, \{ thing: {o}, more: {(← expr .num m).1} })", [← newGroup])
  let cs : List String ← many 1 3 ((·.1) <$> child)
  let children := if cs.length == 1 then cs.headD "" else s!"[{", ".intercalate cs}]"
  return (s!"jsx(\"{← one ["p", "b", "ul"]}\", \{ {", ".intercalate (attributes ++ [s!"children: {children}"])} })", [← newGroup])

/-- A function that runs after the render. It says what it sees, writes state, and can use all that there is. So nothing of that may change any more. -/
partial def handler (n : Nat) : Gen String := do
  let parts ← many 1 2 do
    pick [(3, return s!"see({(← expr .num n).1})"), (1, return s!"see({(← expr .str n).1})"),
      (3, do match ← varsOf .setter with
        | [] => return s!"see({(← expr .nums n).1}.length)"
        | vs => let set ← one vs; pick [(1, return s!"{set.name}((x) => x + {(← expr .num n).1})"), (1, return s!"{set.name}({(← expr .num n).1})")]),
      (1, do match ← varsOf .ref with
        | [] => return "see(0)"
        | vs => let r ← one vs; return s!"see({r.name}.current += {(← expr .num n).1})")]
  freeze (← captured)
  return s!"() => \{ {"; ".intercalate parts}; }"

end

/-! ## Statements -/

def declare (t : Ty) (kind : String) (e : Text) : Gen String := do
  let x ← fresh (match t with | .num => "n" | .str => "s" | .bool => "b" | .nums => "xs" | .thing => "o" | .things => "ts" | .element => "e" | .fn => "f" | .setter => "set" | .ref => "r" | .rest => "rest" | .iter | .chars => "it" | .pattern => "re" | .click => "on")
  -- What is in one another is one group.
  let g ← match e.2 with
    | [] => pure 0
    | g :: gs => join g (g :: gs)
  add { name := x, ty := t, isLet := kind == "let", group := g }
  return s!"{kind} {x} = {e.1};"

/-- Changes something that was made here. -/
def change (n : Nat) : Gen String := do
  let num : Gen String := return (← expr .num n).1
  let otherwise : Gen String := do declare .nums "const" (← expr .nums n)
  pick [
    (5, do match ← own .nums with
      | [] => otherwise
      | vs =>
        let x := (← one vs).name
        pick [(4, return s!"{x}.push({← num});"), (1, return s!"{x}[0] = {← num};"), (1, return s!"{x}.reverse();"), (1, return s!"{x}.sort((a, b) => a - b);"), (1, return s!"{x}.pop();"), (1, return s!"put({x}, {← num});"),
          (1, return s!"{x}.length = {← one ["0", "1"]};")]),
    (4, do match ← own .thing with
      | [] => otherwise
      | vs =>
        let v ← one vs
        let o := v.name
        pick [(3, return s!"{o}.n = {← num};"), (2, return s!"{o}.n += {← num};"), (1, return s!"{o}.s = {(← expr .str n).1};"), (1, return s!"grow({o});"), (1, return s!"{o}.n++;"),
          (1, do let (xs, gs) ← expr .nums n; discard (join v.group (v.group :: gs)); return s!"{o}.xs = {xs};")]),
    (2, do match ← own .things with
      | [] => otherwise
      | vs =>
        let v ← one vs
        pick [(2, do let (o, gs) ← expr .thing n; discard (join v.group (v.group :: gs)); return s!"{v.name}.push({o});"), (1, return s!"if ({v.name}.length > 0) {v.name}[0].n = {← num};")])]

def assign (n : Nat) : Gen String := do
  let vs := (← get).vars.filter (·.isLet)
  if vs.isEmpty then return ← declare .num "let" (← expr .num n)
  let v ← one vs
  if v.ty == .num && (← chance 40) then return s!"{v.name} {← one ["+=", "-=", "*="]} {(← expr .num n).1};"
  let (e, gs) ← expr v.ty n
  -- The variable has one of two objects now.
  discard (join v.group (v.group :: gs))
  return s!"{v.name} = {e};"

/-- Takes something out of an iterator, or looks further in a text. -/
def advance (n : Nat) : Gen String := do
  let num (e : String) : Gen String := declare .num "const" (plain e)
  let it ← own .iter
  let cs ← own .chars
  let re ← own .pattern
  if it.isEmpty && cs.isEmpty && re.isEmpty then
    let t ← one [Ty.iter, .chars, .pattern]
    return ← declare t "const" (← expr t n)
  pick [
    (if it.isEmpty then 0 else 5, do
      let x := (← one it).name
      pick [(2, num s!"{x}.next().value ?? -1"), (2, do let a ← fresh "n"; add { name := a, ty := .num }; return s!"const [{a} = 5] = {x};"), (1, do declare .nums "const" (s!"[...{x}]", [← newGroup])),
        (1, num s!"Math.max(0, ...{x})"), (1, declare .bool "const" (plain s!"{x}.next().done"))]),
    (if cs.isEmpty then 0 else 3, do let x := (← one cs).name; declare .str "const" (plain s!"String({x}.next().value)")),
    (if re.isEmpty then 0 else 5, do
      let x := (← one re).name
      let s := (← expr .str n).1
      pick [(3, declare .bool "const" (plain s!"{x}.test({s})")), (1, num s!"{x}.lastIndex"), (1, num s!"{x}.exec({s})?.index ?? 7"), (1, return s!"{x}.lastIndex = 0;")])]

def anyTy : Gen Ty := pick [(4, pure .num), (2, pure .str), (1, pure .bool), (4, pure .nums), (3, pure .thing), (2, pure .things), (2, pure .element), (2, pure .fn), (1, pure .iter), (1, pure .pattern)]

/-- Takes something apart. -/
def destructure (n : Nat) : Gen String := do
  let part (t : Ty) (x : String) : Gen Unit := add { name := x, ty := t }
  pick [
    (3, do
      let (o, gs) ← expr .thing n
      let (a, b) := (← fresh "n", ← fresh "s")
      let isRest ← chance 30
      let d ← if ← chance 40 then pure s!" = {(← expr .num 1).1}" else pure ""
      part .num a; part .str b
      if isRest then
        let r ← fresh "rest"
        -- The rest is a new object, and can have a list of the old one in it.
        let g ← newGroup
        add { name := r, ty := .rest, group := ← join g (g :: gs) }
        return s!"const \{ n: {a}{d}, s: {b}, ...{r} } = {o};"
      return s!"const \{ n: {a}{d}, s: {b} } = {o};"),
    (3, do
      let (xs, _) ← expr .nums n
      let (a, b) := (← fresh "n", ← fresh "n")
      part .num a; part .num b
      return s!"const [{a} = 1, {b} = 2] = {xs};"),
    (1, do
      let a ← fresh "n"
      let e := (← expr .num n).1
      part .num a
      return s!"const [{a}] = counting({e});")]

mutual

partial def statements (n count : Nat) (inLoop : Bool := false) : Gen (List String) := do (List.range count).mapM fun _ => statement n inLoop

/-- A statement that is no hook and no `return`. -/
partial def statement (n : Nat) (inLoop : Bool := false) : Gen String := do
  let m := n / 2
  let inner (k : Nat) (isLoop : Bool := inLoop) : Gen String := block do return " ".intercalate (← statements m (1 + (← below k)) isLoop)
  pick [
    (7, do let t ← anyTy; declare t (if (t == .num || t == .nums || t == .str) && (← chance 35) then "let" else "const") (← expr t n)),
    (6, change n),
    (4, advance n),
    (3, assign n),
    (2, destructure n),
    (if n > 1 then 3 else 0, do
      let c := (← expr .bool n).1
      let yes ← inner 2
      if ← chance 40 then return s!"if ({c}) \{ {yes} } else \{ {← inner 2} }" else return s!"if ({c}) \{ {yes} }"),
    (if n > 1 && !inLoop then 2 else 0, do
      let i ← fresh "i"
      let k ← one ["2", "3"]
      let body ← block do
        add { name := i, ty := .num }
        return " ".intercalate (← statements m (1 + (← below 2)) true)
      let leave ← if ← chance 25 then pure s!" if ({(← expr .bool 1).1}) {← one ["break", "continue"]};" else pure ""
      return s!"for (let {i} = 0; {i} < {k}; {i}++) \{ {body}{leave} }"),
    (if n > 1 then 1 else 0, do
      let e := (← expr .num n).1
      return s!"switch ({e}) \{ case 0: \{ {← inner 1} break; } case 1: \{ {← inner 1} } default: \{ {← inner 1} } }"),
    (if n > 1 then 1 else 0, do
      let e := (← expr .num n).1
      return s!"try \{ risky({e}); {← inner 2} } catch \{ {← inner 1} }"),
    (if n > 1 then 1 else 0, do
      let l ← fresh "l"
      let c := (← expr .bool 1).1
      return s!"{l}: \{ {← inner 1} if ({c}) break {l}; {← inner 1} }")]

end

/-! ## What React calls -/

/-- Each name in a text, with the one after a dot that follows it. A name after a dot, or before a colon, is that of a property. -/
def namesIn (text : String) : List (String × String) :=
  let isName (c : Char) : Bool := c.isAlphanum || c == '_'
  let rec go : Nat → List Char → List Char → List (String × String)
    | 0, _, _ | _, _, [] => []
    | fuel + 1, before, c :: cs =>
      if !isName c then go fuel (c :: before) cs else
      let name := (c :: cs).takeWhile isName
      let rest := (c :: cs).dropWhile isName
      let path := match rest with
        | '.' :: d :: ds => if isName d && ((d :: ds).dropWhile isName).head? != some '(' then .ofList ((d :: ds).takeWhile isName) else ""
        | _ => ""
      let isProperty := (match before with | '.' :: '.' :: _ => false | '.' :: _ => true | _ => false) || rest.head? == some ':'
      (if isProperty then [] else [(String.ofList name, path)]) ++ go fuel (name.reverse ++ before) rest
  go (text.length + 1) [] text.toList

/-- A function that React calls, with the array of all that it uses from outside. It changes nothing there, and nobody changes any of it after that. With `says` it can say that it runs, but only
when nothing in the array was made in this render: how often it runs then is no question of which object is which. -/
def withArray (g : Gen String) (says : Bool := false) : Gen String := do
  freeze (← captured)
  modify fun s => { s with vars := s.vars.map fun v => { v with isLet := false } }
  let vars := (← get).vars
  let f ← block g
  let used := (namesIn f).filter fun (x, _) => vars.any (·.name == x)
  let isSure := used.all fun (x, _) => vars.any fun v => v.name == x && (!v.ty.isObject || ["items", "o", "things"].contains x)
  let f ← if says && isSure && (← chance 50) then pure ("() => { see(\"memo " ++ toString (← below 9) ++ "\");" ++ .ofList (f.toList.drop 7)) else pure f
  let ds ← (used.map (·.1)).eraseDups.mapM fun x => do
    let paths := (used.filter (·.1 == x)).map (·.2)
    -- One property is enough when nothing else is used of it.
    return if paths.eraseDups.length == 1 && paths.headD "" != "" && (← chance 40) then s!"{x}.{paths.headD ""}" else x
  return s!"{f}, [{", ".intercalate ds}]"

/-- `useMemo` and `useCallback`. -/
def memo (n : Nat) : Gen String := do
  let named (t : Ty) (e : String) : Gen String := do
    let g ← newGroup
    freeze [g]
    declare t "const" (e, if t.isObject then [g] else [])
  pick [
    (3, do
      let t ← one [Ty.num, .str, .nums, .nums, .thing, .things, .element]
      let e ← withArray do return s!"() => ({(← expr t n).1})"
      named t s!"useMemo({e})"),
    (3, do
      let t ← one [Ty.num, .nums, .nums, .thing, .things]
      let e ← withArray (do
        let first ← statements (n / 2) (1 + (← below 3))
        let early ← if ← chance 30 then do let c := (← expr .bool 1).1; pure [s!"if ({c}) return {(← expr t (n / 2)).1};"] else pure []
        return s!"() => \{ {" ".intercalate (first ++ early)} return {(← expr t n).1}; }") (says := true)
      named t s!"useMemo({e})"),
    (2, do
      let e ← withArray do return (← expr .fn n).1
      named .fn s!"useCallback({e})"),
    (2, do
      let e ← withArray (handler n)
      named .click s!"useCallback({e})")]

/-- A hook. What it gets and gives is there for good. -/
def hook (n : Nat) : Gen String := do
  let num : Gen String := return (← expr .num n).1
  let prims : Gen (List String) := return (← many 0 2 (variable_ .num (return plain "1"))).map (·.1) |>.eraseDups
  pick [
    (4, do
      let e ← num
      let (x, set) := (← fresh "n", ← fresh "set")
      add { name := x, ty := .num }; add { name := set, ty := .setter }
      return s!"const [{x}, {set}] = useState({e});"),
    (1, do
      let e := (← expr .thing n).1
      let x ← fresh "o"
      add { name := x, ty := .thing }
      return s!"const [{x}] = useState(() => ({e}));"),
    (2, do
      let (xs, gs) ← expr .nums n
      freeze gs
      let e ← num
      let x ← fresh "n"
      add { name := x, ty := .num }
      return s!"const {x} = useSum({xs}, {e});"),
    (1, do
      let (o, gs) ← expr .thing n
      freeze gs
      let (x, y) := (← fresh "o", ← fresh "n")
      add { name := x, ty := .thing }; add { name := y, ty := .num }
      return s!"const \{ thing: {x}, count: {y} } = useThing({o});"),
    (2, do
      let ds ← prims
      return s!"useEffect(() => \{ see(\"effect {← below 9} \" + [{", ".intercalate ds}]); }, [{", ".intercalate ds}]);"),
    (1, do
      let x ← fresh "r"
      let e ← num
      add { name := x, ty := .ref }
      return s!"const {x} = useRef({e});"),
    (5, memo n)]

/-- The component with this number. -/
def component (seed : Nat) : String := (StateT.run (m := Id) (s := { seed := (UInt64.ofNat seed + 1) * 0x9E3779B97F4A7C15 }) do
  let n := 1 + seed % 4
  -- What comes from outside belongs to others.
  let params : List Var := [⟨"n", .num, false, 0⟩, ⟨"m", .num, false, 0⟩, ⟨"s", .str, false, 0⟩, ⟨"flag", .bool, false, 0⟩, ⟨"items", .nums, false, 0⟩, ⟨"o", .thing, false, 0⟩, ⟨"things", .things, false, 0⟩]
  params.forM add
  let first ← (List.range (1 + seed / 4 % 4)).mapM fun _ => do if ← chance 45 then hook n else statement n
  let early ← if ← chance 30 then do
      let c := (← expr .bool n).1
      pure [s!"if ({c}) return {← block do if ← chance 20 then pure "null" else return (← element n).1};"]
    else pure []
  let more ← statements n (seed / 16 % 5)
  let last ← element (n + 1)
  return s!"function C{seed}(\{ n, m, s, flag, items, o, things }) \{\n  {"\n  ".intercalate (first ++ early ++ more)}\n  return {last.1};\n}").1

/-- The props of each render, and whether the handlers are called after it. Each render changes only some of them, and sometimes an object becomes another one that looks the same. -/
def props (seed : Nat) : List String := (StateT.run (m := Id) (s := { seed := (UInt64.ofNat seed + 7) * 0x9E3779B97F4A7C15 }) do
  let values : List (String × List String) := [("n", ["0", "-0", "1", "2", "NaN", "0"]), ("m", ["1", "2", "3"]), ("s", ["\"a\"", "\"b\"", "\"\""]), ("flag", ["true", "false"]), ("items", ["A", "B", "C", "E"]), ("o", ["O", "P", "Q"]),
    ("things", ["T", "U", "V"])]
  let mut now ← values.mapM fun (x, vs) => return (x, ← one vs)
  let mut all := []
  for _ in List.range 6 do
    all := all ++ [s!"[\{ {", ".intercalate (now.map fun (x, v) => s!"{x}: {v}")} }, {if ← chance 40 then "true" else "false"}]"]
    now ← now.mapM fun (x, v) => do if ← chance 25 then return (x, ← one ((values.lookup x).getD [v])) else return (x, v)
  return all).1

/-! ## React -/

/-- What stands for React, and the functions that the components use. Each instance of a component has its caches and its state, by the order in which a render asks for them. -/
def prelude_ : String := "
\"use strict\";
const empty = {};
let current = null, log = [], later = [], handlers = [];
const see = (x) => { log.push(Object.is(x, -0) ? '-0' : String(x)); return x; };
const instance = () => ({ caches: [], states: [], effects: [], nextCache: 0, nextState: 0, nextEffect: 0, parts: {} });
function _c(n) { if (current === null) throw new RangeError('no render'); const i = current.nextCache++; if (i === current.caches.length) current.caches.push(Array(n).fill(empty)); return current.caches[i]; }
function _changed(a, b) { return a !== b ? a === a || b === b : a === 0 && 1 / a !== 1 / b; }
function useState(x) {
  const me = current, i = me.nextState++;
  if (!(i in me.states)) { const s = me.states[i] = [typeof x === 'function' ? x() : x, (y) => { s[0] = typeof y === 'function' ? y(s[0]) : y; }]; }
  return [me.states[i][0], me.states[i][1]];
}
function useRef(x) { return useState({ current: x })[0]; }
function useMemo(f, ds) { const me = current, i = me.nextState++, old = me.states[i]; if (old === undefined || ds.some((d, k) => !Object.is(d, old[1][k]))) me.states[i] = [f(), ds]; return me.states[i][0]; }
function useCallback(f, ds) { return useMemo(() => f, ds); }
function useEffect(f, ds) { const me = current, i = me.nextEffect++, old = me.effects[i]; me.effects[i] = ds; if (old === undefined || ds.some((d, k) => !Object.is(d, old[k]))) later.push(f); }
function jsx(type, props, key) { return { type, props, key }; }
function draw(x, parts, at) {
  if (x === null || x === undefined || typeof x === 'boolean') return '';
  if (Array.isArray(x)) return x.map((y, i) => draw(y, parts, at + '.' + i)).join(',');
  if (typeof x !== 'object') return Object.is(x, -0) ? '-0' : String(x);
  if (typeof x.type === 'function') return '(' + perform(parts[at] ?? (parts[at] = instance()), x.type, x.props) + ')';
  const names = Object.keys(x.props).filter((k) => k !== 'children');
  for (const k of names) if (typeof x.props[k] === 'function') handlers.push(x.props[k]);
  return '<' + x.type + names.map((k) => ' ' + k + '=' + (typeof x.props[k] === 'function' ? 'f' : x.props[k])).join('') + '>' + draw(x.props.children, parts, at + '/') + '</>';
}
function perform(me, C, props) {
  const before = current;
  current = me; me.nextCache = me.nextState = me.nextEffect = 0;
  let x;
  try { x = C(props); } finally { current = before; }
  return draw(x, me.parts, '');
}
function render(C, all) {
  const me = instance();
  for (const [props, clicks] of all) {
    log = []; later = []; handlers = [];
    let shown;
    try { shown = perform(me, C, props); } catch (e) { shown = 'throws ' + (e instanceof Error ? e.name + ' ' + e.message : e); }
    for (const f of later) f();
    if (clicks) for (const f of handlers) f();
    print(shown + ' | ' + log.join(' '));
  }
}
const total = (xs) => xs.reduce((a, b) => a + b, 0);
const pair = (a, b) => [a, b];
const make = (n, s) => ({ n, s });
const put = (xs, x) => { xs.unshift(x); return xs.length; };
const grow = (o) => { o.n = o.n * 2; o.s += '.'; };
const risky = (n) => { if (!(n < 3)) throw 'risky'; return n; };
function* counting(n) { yield n; yield n + 1; }
function Row({ thing, more }) { const list = [thing.n, more]; return jsx('i', { children: [thing.s, list, thing.xs] }); }
function useSum(xs, n) { const all = [...xs, n]; const [first] = useState(n); return total(all) + first; }
function useThing(o) { const [count, set] = useState(0); const thing = { n: o.n + count, s: o.s }; return { thing, count, set }; }
const A = [1, 2], B = [1, 2], C = [], E = [3, 0, -1];
const O = { n: 1, s: 'o' }, P = { n: 1, s: 'o' }, Q = { n: -0, s: 'q', xs: A };
const T = [O, Q], U = [O, Q], V = [];
"

def script (seed : Nat) : Except String Script := read (Facts.Source.ofString (prelude_ ++ component seed ++ s!"\nrender(C{seed}, [{", ".intercalate (props seed)}]);\n"))

/-! ## The runs -/

inductive Outcome where
  /-- It remembers this many blocks, and shows the same. -/
  | same (blocks : Nat)
  /-- It remembers nothing. -/
  | forgets (why : String)
  | stops (why : String)
  | wrong (what : String)

def outcome (r : Ready) (seed : Nat) : Outcome := Id.run do
  let name := s!"C{seed}"
  let s ← match script seed with
    | .ok s => s
    | .error why => return .wrong s!"  {component seed}\n  can't be read: {why}"
  let a ← match r.asIs (Facts.Syntax.print s) with
    | .ok a => a
    | .error why => return .stops s!"{why}\n  {component seed}"
  let fs := compile s
  let blocks ← match fs.lookup name with
    | some (.ok { verdict := .remembers n, .. }) => n
    | some (.ok { verdict := .exact why, .. }) => return .forgets (why.getD "")
    | some (.ok _) => return .forgets "left alone"
    | some (.error why) => return .forgets s!"{why}\n  {component seed}"
    | none => return .wrong "  isn't there"
  let text := (fs.lookup name).bind (·.toOption) |>.elim "" fun w => Facts.Source.toText (Facts.Syntax.print [.func w.text])
  match r.asIs (Facts.Syntax.print (withFunctions s (fs.filterMap fun (x, f) => f.toOption.map fun w => (x, w.text)))) with
  | .error why => return .wrong s!"  {component seed}\n  {text}\n  {why}"
  | .ok b =>
    if a == b then return .same blocks
    let (x, y, i) := match ((a.printed.zip b.printed).zipIdx).find? fun ((x, y), _) => x != y with
      | some ((x, y), i) => (x, y, i)
      | none => (a.ended, b.ended, a.printed.length)
    return .wrong s!"  {component seed}\n  {text}\n  props: {"; ".intercalate ((props seed).take (i + 1))}\n  render {i + 1} as it is: {x}\n  render {i + 1} compiled: {y}"

/-- `react-compiler-check components <first> <count>` -/
def main (first count : Nat) : IO UInt32 := do
  let r ← IO.ofExcept ready
  let tasks := (List.range count).map fun i => (first + i, Task.spawn fun _ => outcome r (first + i))
  let mut same := (0, 0)
  let mut wrong := []
  let mut others : Std.HashMap String (Nat × String) := {}
  for (seed, t) in tasks do
    let note (what why : String) := fun (m : Std.HashMap String (Nat × String)) =>
      let key := s!"{what}: {(((why.splitOn "\n").headD "").splitOn ": ").headD ""}"
      let this := s!"{seed}:{"\n".intercalate ("" :: (why.splitOn "\n").tail)}"
      m.insert key (match m[key]? with | some (n, other) => (n + 1, if this.length < other.length then this else other) | none => (1, this))
    match t.get with
    | .same n => same := (same.1 + 1, same.2 + n)
    | .forgets why => others := note "remembers nothing" why others
    | .stops why => others := note "stops" why others
    | .wrong what => wrong := s!"{seed} is wrong:\n{what}" :: wrong
  for what in (wrong.mergeSort fun a b => a.length ≤ b.length).take 6 do IO.println what
  IO.println s!"{count} components: {same.1} remember {same.2} blocks and show the same, {wrong.length} are wrong"
  for (key, n, this) in others.toList.mergeSort fun a b => b.2.1 ≤ a.2.1 do IO.println s!"  {n}  {key}\n    {this}"
  return if wrong.isEmpty then 0 else 1

end Tests.Components
