import Ecma.Utf16
import Facts.Source
import ReactCompiler.Choose.InferTypes
import ReactCompiler.Code.Instruction
import ReactCompiler.Rules

/-!
# The instructions of JavaScript, as the passes that choose the blocks see them

`look` says what each instruction of `ReactCompiler.Code` is in `InstructionValue`, and `role` what it is for the rules of React.
-/

namespace ReactCompiler.Code

open Std (TreeMap)
open Choose (Look Arg Part Binding Types)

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
  /-- The functions of React that make elements. -/
  runtime : TreeMap Nat Unit := {}

def Sources.of (fs : List (Graph.Function Op Ask)) : Sources := fs.foldl (init := {}) fun s f => f.blocks.foldl (init := s) fun s b => b.instrs.foldl (init := s) fun s i => match i.action with
  | .op (.array is) xs _ _ => { s with arrays := s.arrays.insert i.lvalue.decl ((Item.args is xs).filterMap fun | .one x => some x | _ => none) }
  | .op (.object ms) xs _ _ => { s with objects := s.objects.insert i.lvalue.decl (Member.split ms xs).2 }
  | .op (.primitive (.string t)) _ _ _ => { s with strings := s.strings.insert i.lvalue.decl (Facts.Source.toText (Ecma.Utf16.units t)) }
  | .op .getIterator [x] _ _ => { s with collections := s.collections.insert i.lvalue.decl x }
  | .op (.loadGlobal (.importSpecifier _ m n) _) _ _ _ =>
    if ["react/jsx-runtime", "react/jsx-dev-runtime"].contains m && ["jsx", "jsxs", "jsxDEV"].contains n then { s with runtime := s.runtime.insert i.lvalue.decl () } else s
  | _ => s

/-- `jsx(tag, { … }, key)`: the children are a property there, and an array when there are several. -/
def Sources.jsx (s : Sources) (tag : Option Place) (name : String) (members : List (Option String × Place)) (object key : Option Place) : Look :=
  let children := (members.filter (·.1 = some "children")).map Prod.snd
  let attributes := members.filter (·.1 ≠ some "children") ++ object.toList.map (none, ·) ++ key.toList.map (some "key", ·)
  .jsx tag name attributes (children.flatMap fun x => (s.arrays.getD x.decl []) ++ [x]) (object.toList ++ children.filter fun x => s.arrays.contains x.decl)

/-- `jsxDEV(tag, { … }, key, …)`, which `lower` leaves as a call. The object is made before it, and only for it. -/
def Sources.element (s : Sources) (tag props : Place) (more : List Arg) : Look :=
  let key := match more with
    | .one x :: _ => some x
    | _ => none
  let (tag, name) := match s.strings[tag.decl]? with
    | some n => (none, n)
    | none => (some tag, "")
  match s.objects[props.decl]? with
  | some ms => match s.jsx tag name ms none key with
    | .jsx tag name as children parts => .jsx tag name as (children ++ [props]) (props :: parts)
    | look => look
  | none => s.jsx tag name [] (some props) key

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
    | .call is, f :: xs, _ => match s.runtime[f.decl]?, Item.args is xs with
      | some _, .one tag :: .one props :: more => s.element tag props more
      | _, args => .call f args
    | .methodCall is, x :: f :: xs, _ => .callMethod x f (Item.args is xs)
    | .new is, f :: xs, _ => .new f (Item.args is xs)
    | .jsx tag props hasKey, _ :: xs, _ =>
      let (tag, name, xs) := match tag, xs with
        | .value, x :: xs => (some x, "", xs)
        | .builtin n, xs => (none, n, xs)
        | _, xs => (none, "", xs)
      let (xs, key) := if hasKey then (xs.dropLast, xs.getLast?) else (xs, none)
      match props with
      | some ms => s.jsx tag name (Member.split ms xs).2 none key
      | none => s.jsx tag name [] xs.head? key
    | .jsxFragment ms hasKey, _ :: tag :: xs, _ =>
      let (xs, key) := if hasKey then (xs.dropLast, xs.getLast?) else (xs, none)
      s.jsx (some tag) "" (Member.split ms xs).2 none key
    | .object ms, xs, _ => let (ks, vs) := Member.split ms xs; .object ks (vs.map Prod.snd)
    | .extend ms, x :: xs, _ => let (ks, vs) := Member.split ms xs; .extend x ks (vs.map Prod.snd)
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
    | .iteratorClose, [x], _ => .close x
    | .getProperties, [x], _ => .getProperties x
    | .nextPropertyOf, [x], [y] => .advance x none y
    | .update .., [x], [y] => .update y x
    | .declareContext isHoisted, _, _ => .declareContext (if isHoisted then kind else .let) i.lvalue
    | .loadContext, [x], _ => .loadContext x
    | .storeContext _, [x, y], _ => .storeContext kind x y
    | .updateContext .., [x], _ => .updateContext x
    | .destructure p, [x], ys => let (isArray, parts) := p.parts ys; .pattern kind isArray parts x
    | .debugger, _, _ => .debugger
    | .startMemoize n ds, xs, _ => .startMemoize n (xs.zipIdx.map fun (x, i) => { place := x, path := ((ds.getD [])[i]?).getD [] })
    | .finishMemoize n, [x], _ => .finishMemoize n x
    | _, _, _ => .unsupported

/-- What a call is when React Compiler knows the function: `String(a)` only looks at `a`, `a.slice()` makes an object that has in it what is in `a`, and `a.push(b)` changes `a`. -/
def known (types : Types) (f : Place) (args : List Arg) : Option Rules.Role := do
  let c ← types.signature? (types.get f)
  let n := args.length
  let effects := c.params.take n ++ if c.params.length < n then c.rest.toList else []
  guard (effects.all (· matches .read | .freeze | .capture | .mutateIteratorMaybe))
  match c.callee with
  | .read | .freeze | .capture => if c.returns matches .primitive then some .reads else some .finds
  | .store => some .stores
  | _ => none

/-- What an instruction is for the rules of React. `types` say which functions are hooks, those whose names begin with *use*, and which ones are known. The rules are about what this says: with
`a.push(b)` also that `a` is an array, and that nobody has given another meaning to `push`. -/
def _root_.ReactCompiler.Choose.Look.role (types : Types) : Look → Rules.Role
  | .array _ | .object .. | .regExp | .getProperties _ | .declareContext .. => .makes
  | .getIterator _ => .finds
  | .pattern _ _ parts _ => if parts.any (· matches .rest _) then .finds else .reads
  | .function _ | .objectMethod _ => .closes
  | .jsx .. | .jsxFragment .. => .shows
  | .storeProperty .. | .storeElement .. | .deleteProperty .. | .deleteElement .. | .extend .. | .storeContext .. | .updateContext _ | .advance .. | .iteratorNext .. | .close _ => .stores
  | .call f args | .callMethod _ f args => match types.hook? f with
    | some h => if h == "useRef" then .lends else .hook
    | none => if types.isUse f then .hook else (known types f args).getD .calls
  | .new f args => (known types f args).getD .calls
  | .taggedTemplate _ | .await _ | .storeGlobal .. | .unsupported => .calls
  -- whatever the operands are, the value is a primitive one
  | .primitive .. | .jsxText | .binary .. | .unary .. | .template _ | .update .. => .computes
  | _ => .reads

end ReactCompiler.Code
