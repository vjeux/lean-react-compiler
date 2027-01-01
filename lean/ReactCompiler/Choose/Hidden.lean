import ReactCompiler.Choose.InferTypes
import ReactCompiler.Choose.Look

/-!
# Code that runs although nobody calls it

A getter runs where a property is read, a setter where one is written, `valueOf` and `toString` where an object becomes a number or a text, and an iterator where somebody goes over something. A
proxy has a trap for each of these. Such code can change what a render has made, as any function can, and the Rules of React allow it. So an instruction that can come to it is taken for a call of a
function that nobody knows.

That isn't so when nothing like that is there: the value is primitive, or one of the objects that the function has written down, or one of the language's own. And it makes no difference for what
nobody may change, such as the props.

The original expects this only of iterators, and not in all places. So with `const [a] = numbers()`, where `numbers` is a generator, it shows other things than the source.
-/

namespace ReactCompiler.Choose

/-- A property of it is just there. Of a function that is only called nothing is known. -/
def Types.isPlain (t : Types) (x : Place) : Bool :=
  t.isPrimitive x || t.isCollection x || t.isRef x || t.isJsx x || t.hasShape x "BuiltInObject" || t.get x matches .function (some _) _ _

/-- Functions of the language that make a text or a number of their arguments, -/
def converting : List String :=
  ["String", "Number", "parseInt", "parseFloat", "isNaN", "isFinite", "encodeURI", "encodeURIComponent", "decodeURI", "decodeURIComponent", "Date",
    "Math.max", "Math.min", "Math.trunc", "Math.ceil", "Math.floor", "Math.pow"].map ("globalThis." ++ ·) ++ ["BuiltInArray.at", "BuiltInArray.slice", "BuiltInArray.join"]

/-- or read all that is in them, -/
def reading : List String := ["globalThis.Object.keys", "globalThis.Object.entries", "globalThis.Object.values", "BuiltInArray.concat"]

/-- or make a text of the object that they belong to. -/
def showing : List String := ["BuiltInArray.join", "BuiltInObject.toString"]

/-- The operands of an instruction whose code could run. The types have to be certain. -/
def Look.hidden (t : Types) (l : Look) : List Place := match l with
  | .pattern _ true _ x | .getIterator x => goes [x]
  | .pattern _ false _ x | .loadProperty x _ | .deleteProperty x _ | .getProperties x => reads [x]
  | .storeProperty x _ _ => reads [x]
  | .loadElement x k | .loadForUpdate x k _ | .storeElement x k _ | .deleteElement x k => reads [x] ++ converts [k]
  | .array args => goes (spread args)
  | .object _ _ spreads _ | .extend _ _ _ spreads => reads spreads
  | .jsx _ _ attributes _ _ => reads (attributes.filterMap fun (n, x) => if n.isNone then some x else none)
  | .binary op x y => match op with
    | "===" | "!==" => []
    | "in" => converts [x] ++ reads [y]
    | "instanceof" => reads [y]
    | _ => converts [x, y]
  | .unary op x => if ["!", "typeof", "void"].contains op then [] else converts [x]
  | .template xs => converts xs
  | .update _ x => converts [x]
  | .call f args | .new f args => called none f args
  | .callMethod x f args => called (some x) f args
  | _ => []
where
  goes (xs : List Place) : List Place := xs.filter fun x => !(t.isCollection x || t.isPrimitive x)
  reads (xs : List Place) : List Place := xs.filter (!t.isPlain ·)
  converts (xs : List Place) : List Place := xs.filter (!t.isPrimitive ·)
  spread (args : List Arg) : List Place := args.filterMap fun
    | .spread x => some x
    | _ => none
  /-- A function that isn't known is a call in any case. -/
  called (object : Option Place) (f : Place) (args : List Arg) : List Place := match t.get f with
    | .function (some name) _ _ =>
      let c := t.signature? (t.get f)
      let places := args.filterMap Arg.place?
      goes (spread args ++ args.zipIdx.filterMap fun
        | (.one x, n) => if (c.bind fun c => c.params[n]? <|> c.rest) = some .mutateIteratorMaybe then some x else none
        | _ => none) ++
      (if converting.contains name then converts places else []) ++ (if reading.contains name then reads places else []) ++ (if showing.contains name then converts object.toList else [])
    | _ => goes (spread args)

end ReactCompiler.Choose
