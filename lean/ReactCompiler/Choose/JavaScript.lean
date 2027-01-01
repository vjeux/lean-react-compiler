import Ecma.Utf16
import Facts.Source
import ReactCompiler.Choose.InferMutationAliasingEffects
import ReactCompiler.Code.Instruction
import ReactCompiler.Rules

/-!
# The instructions of JavaScript, as the passes that choose the blocks see them

`look` says what each instruction of `ReactCompiler.Code` is in `InstructionValue`, and `role` what it is for the rules of React.
-/

namespace ReactCompiler.Code

open Std (TreeMap TreeSet)
open Choose (Look Arg Part Binding Types Doings)

def Global.binding : Global → Binding
  | .importDefault n m => .importDefault n m
  | .importNamespace n m => .importNamespace n m
  | .importSpecifier n m i => .importSpecifier n m i
  | .moduleLocal n => .moduleLocal n
  | .global n => .global n

def BinaryOperator.text : BinaryOperator → String
  | .add => "+" | .subtract => "-" | .multiply => "*" | .divide => "/" | .remainder => "%" | .power => "**" | .leftShift => "<<" | .rightShift => ">>" | .rightShiftZero => ">>>"
  | .and => "&" | .or => "|" | .xor => "^" | .less => "<" | .greater => ">" | .lessEqual => "<=" | .greaterEqual => ">=" | .equal => "==" | .notEqual => "!=" | .same => "===" | .notSame => "!=="
  | .in => "in" | .instanceof => "instanceof"

/-- The operands with what they are in the source. -/
def Item.args : List Item → List Place → List Arg
  | .hole :: is, xs => .hole :: args is xs
  | .one :: is, x :: xs => .one x :: args is xs
  | .spread :: is, x :: xs => .spread x :: args is xs
  | _, _ => []

def _root_.ReactCompiler.Property.text : Property → String
  | .name n => n
  | .index n => toString n

/-- The names that are computed, and the values with their names. One without a name is a spread, or has a computed one. -/
def Member.split : List Member → List Place → List Place × List (Option String × Place)
  | .named n :: ms, x :: xs | .plain n :: ms, x :: xs | .method n :: ms, x :: xs => let (ks, vs) := split ms xs; (ks, (some n.text, x) :: vs)
  | .computed :: ms, k :: x :: xs | .computedMethod :: ms, k :: x :: xs => let (ks, vs) := split ms xs; (k :: ks, (none, x) :: vs)
  | .spread :: ms, x :: xs => let (ks, vs) := split ms xs; (ks, (none, x) :: vs)
  | _, _ => ([], [])

/-- The values after `...`. -/
def Member.spreads : List Member → List Place → List Place
  | .named _ :: ms, _ :: xs | .plain _ :: ms, _ :: xs | .method _ :: ms, _ :: xs | .computed :: ms, _ :: _ :: xs | .computedMethod :: ms, _ :: _ :: xs => spreads ms xs
  | .spread :: ms, x :: xs => x :: spreads ms xs
  | _, _ => []

/-- The parts of an array, which have their places for names. -/
def Pattern.items : Nat → List Item → List Place → List Part
  | n, .hole :: is, xs => items (n + 1) is xs
  | n, .one :: is, x :: xs => .one (some (toString n)) x :: items (n + 1) is xs
  | n, .spread :: is, x :: xs => .rest x :: items (n + 1) is xs
  | _, _, _ => []

def Pattern.parts : Pattern → List Place → Bool × List Part
  | .array is, xs => (true, items 0 is xs)
  | .object names rest, xs => (false, (names.zip xs).map (fun (n, x) => .one (some n.text) x) ++ if rest then (xs.drop names.length).map .rest else [])

/-- Where the values of some variables come from, in a function and those within it. -/
structure Sources where
  /-- The elements of an array. -/
  arrays : TreeMap Nat (List Place) := {}
  /-- The properties of an object. -/
  objects : TreeMap Nat (List (Option String × Place)) := {}
  strings : TreeMap Nat String := {}
  /-- What an iterator goes over. -/
  collections : TreeMap Nat Place := {}
  /-- The variables that get their place directly before their value: nobody needs them before the declaration. -/
  atOnce : TreeMap Nat Unit := {}
  /-- The values of the calls of `useMemo` and `useCallback` that were left out, as the copies before the marks have them. -/
  copies : TreeMap Nat Place := {}

/-- With what the instructions of a block say. -/
def Sources.add (s : Sources) : List (Graph.Instr Op) → Sources
  | [] => s
  | i :: is => add (match i.action with
    | .op (.array is) xs _ _ => { s with arrays := s.arrays.insert i.lvalue.decl ((Item.args is xs).filterMap fun | .one x => some x | _ => none) }
    | .op (.object ms) xs _ _ => { s with objects := s.objects.insert i.lvalue.decl (Member.split ms xs).2 }
    | .op (.primitive (.string t)) _ _ _ => { s with strings := s.strings.insert i.lvalue.decl (Facts.Source.toText (Ecma.Utf16.units t)) }
    | .op .getIterator [x] _ _ => { s with collections := s.collections.insert i.lvalue.decl x }
    | .load x => match is with
      | ⟨_, _, .op (.finishMemoize n) .., _⟩ :: _ => { s with copies := s.copies.insert n { i.lvalue with loc := x.loc } }
      | _ => s
    | .op (.declareContext _) _ _ _ => match is with
      | ⟨_, _, .op (.storeContext _) (x :: _) _ _, _⟩ :: _ => if x.decl = i.lvalue.decl then { s with atOnce := s.atOnce.insert x.decl () } else s
      | _ => s
    | _ => s) is

def Sources.of (fs : List (Graph.Function Op Ask)) : Sources := fs.foldl (fun s f => f.blocks.foldl (fun s b => s.add b.instrs) s) {}

/-- `jsx(tag, { … }, key)`: the children are a property there, and an array when there are several. -/
def Sources.jsx (s : Sources) (tag : Option Place) (name : String) (members : List (Option String × Place)) (object key : Option Place) : Look :=
  let children := (members.filter (·.1 = some "children")).map Prod.snd
  let attributes := members.filter (·.1 ≠ some "children") ++ object.toList.map (none, ·) ++ key.toList.map (some "key", ·)
  .jsx tag name attributes (children.flatMap fun x => (s.arrays.getD x.decl []) ++ [x]) (object.toList ++ children.filter fun x => s.arrays.contains x.decl)

def Sources.look (s : Sources) (i : Graph.Instr Op) : Look := match i.action with
  | .load x => .load x
  | .store k x y => .store k x y
  | .declare k x => .declare k x
  | .op o xs kind targets => match o, xs, targets with
    | .primitive (.string t), _, _ => .primitive (some (Facts.Source.toText (Ecma.Utf16.units t)))
    | .primitive p, _, _ => .primitive none (p matches .undefined | .null)
    | .jsxText _, _, _ => .jsxText
    | .binary o, [x, y], _ => .binary o.text x y
    | .unary o, [x], _ => .unary (match o with | .plus | .numeric => "+" | .minus => "-" | .not => "!" | .complement => "~" | .typeof => "typeof" | .void => "void") x
    | .toText, [x], _ | .toKey, [x], _ => .unary "" x
    | .typeCast, [x], _ => .typeCast x
    | .call is, f :: xs, _ => .call f (Item.args is xs)
    | .methodCall is, x :: f :: xs, _ => .callMethod x f (Item.args is xs)
    | .new is, f :: xs, _ => .new f (Item.args is xs)
    | .jsx _ tag props more, xs, _ =>
      let (tag, name, xs) := match tag, xs with
        | .value, x :: xs => (some x, "", xs)
        | .builtin n, xs => (none, n, xs)
        | _, xs => (none, "", xs)
      let (xs, key) := (xs.take (xs.length - more), xs[xs.length - more]?)
      match props with
      | some ms => s.jsx tag name (Member.split ms xs).2 none key
      | none => s.jsx tag name [] xs.head? key
    | .jsxFragment _ _ ms more, xs, _ => s.jsx none "" (Member.split ms (xs.take (xs.length - more))).2 none xs[xs.length - more]?
    | .object ms, xs, _ => let (ks, vs) := Member.split ms xs; .object ks (vs.map Prod.snd) (Member.spreads ms xs) (ms.contains (.named (.name "__proto__")))
    | .extend ms, x :: xs, _ => let (ks, vs) := Member.split ms xs; .extend x ks (vs.map Prod.snd) (Member.spreads ms xs)
    | .array is, xs, _ => .array (Item.args is xs)
    | .regExp .., _, _ => .regExp
    | .metaProperty .., _, _ => .metaProperty
    | .propertyLoad p, [x], _ => .loadProperty x p
    | .computedLoad, [x, k], _ => .loadElement x k
    | .loadForUpdate, [x, k], [y] => .loadForUpdate x k y
    | .propertyStore p, [x, y], _ => .storeProperty x p y
    | .computedStore, [x, k, y], _ => .storeElement x k y
    | .propertyDelete p, [x], _ => .deleteProperty x p
    | .computedDelete, [x, k], _ => .deleteElement x k
    | .loadGlobal b _, _, _ => .loadGlobal b.binding
    | .storeGlobal n, [x], _ => .storeGlobal n x
    | .function f _, _, _ => .function f
    | .objectMethod f _, _, _ => .objectMethod f
    | .taggedTemplate _, [x], _ => .taggedTemplate x
    | .template _, xs, _ => .template xs
    | .await, [x], _ => .await x
    | .getIterator, [x], _ => .getIterator x
    | .iteratorNext, [x], [y] => .advance x s.collections[x.decl]? y
    | .iteratorClose, [x], _ => .close x s.collections[x.decl]?
    | .getProperties, [x], _ => .getProperties x
    | .nextPropertyOf, [x], [y] => .advance x none y
    | .update .., [x], [y] => .update y x
    | .declareContext isHoisted, _, _ => .declareContext (if isHoisted && !s.atOnce.contains i.lvalue.decl then kind else .let) i.lvalue
    | .loadContext, [x], _ => .loadContext x
    | .storeContext _, [x, y], _ => .storeContext kind x y
    | .updateContext .., [x], _ => .updateContext x
    | .destructure p, [x], ys => let (isArray, parts) := p.parts ys; .pattern kind isArray parts x
    | .debugger, _, _ => .debugger
    | .startMemoize n, xs, _ => .startMemoize n (xs.map fun x => { root := .inl x, loc := x.loc }) (some i.loc)
    | .finishMemoize n, _, _ => .finishMemoize n (s.copies.getD n default)
    | _, _, _ => .unsupported

/-- What a call is when React Compiler knows the function: `String(a)` only looks at `a`, and `createElement(a)` gives `a` to React. It is a call of a function that nobody knows when there are
arguments of which nothing is said. -/
def known (types : Types) (f : Place) (args : List Arg) : Option Rules.Role := do
  let c ← types.signature? (types.get f)
  let n := args.length
  guard (n ≤ c.params.length || c.rest.isSome)
  let effects := c.params.take n ++ if c.params.length < n then c.rest.toList else []
  if c.rest = some .freeze && c.value matches .frozen && effects.all (· matches .freeze) then return .shows
  guard (effects.all (· matches .read | .capture | .mutateIteratorMaybe) && c.callee matches .read | .capture && c.returns matches .primitive)
  return .reads

/-- What an instruction is for the rules of React. `types` say which functions are hooks, those whose names begin with *use*, and which ones are known. It's `calls` unless there is a reason for
something else. `react-compiler-check roles` runs scripts and sees whether each instruction does what this says. -/
def _root_.ReactCompiler.Choose.Look.role (types : Types) (l : Look) : Rules.Role := match l with
  | .call f args | .callMethod _ f args => match types.hook? f with
    | some h => if h == "useRef" then .lends else .hook
    | none => if types.isUse f then .hook else (known types f args).getD .calls
  | .new f args => (known types f args).getD .calls
  -- no code runs here, whatever the operands are
  | .array args => if args.any (· matches .spread _) then .calls else .makes
  | .object _ _ spreads _ => if spreads.isEmpty then .makes else .calls
  | .loadContext _ | .typeCast _ => .makes
  | .function _ => .closes
  | .binary "===" .. | .binary "!==" .. | .unary "!" _ | .unary "typeof" _ => .tells
  -- a pass can add one only when it's this
  | .startMemoize .. | .finishMemoize .. => .computes
  -- it can run here
  | .primitive .. | .jsxText | .binary .. | .unary .. | .template _ | .update .. => .computes
  | .loadProperty .. | .loadElement .. | .loadForUpdate .. | .loadGlobal _ => .reads
  | .pattern _ _ parts _ => if parts.any (· matches .rest _) then .calls else .reads
  -- an element that nobody changes. What `{...x}` reads can run a getter
  | .jsx _ _ attributes _ _ => if attributes.any (·.1.isNone) then .reads else .shows
  | .jsxFragment .. => .shows
  | _ => .calls

/-- Whether it makes methods of some of its operands. They are functions, and get their object now. -/
def hasMethods : Op → Bool
  | .object ms | .extend ms | .jsx _ _ (some ms) _ | .jsxFragment _ _ ms _ => ms.any (· matches .method _ | .computedMethod)
  | _ => false

/-- The same for an action, where `Look` doesn't say all. -/
def roleOf (types : Types) (look : Action Op → Look) (a : Action Op) : Rules.Role := match a, (look a).role types with
  | .op .toKey .., .computes => .reads -- it can be a Symbol, which is an object for the machine
  | .op o .., r => if hasMethods o then .calls else r
  | _, r => r

end ReactCompiler.Code
