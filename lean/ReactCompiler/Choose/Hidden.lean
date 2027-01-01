import ReactCompiler.Choose.InferTypes
import ReactCompiler.Choose.Look

/-!
# Code that runs although nobody calls it

A getter runs where a property is read, a setter where one is written, `valueOf` and `toString` where an object becomes a number or a text, and an iterator where somebody goes over something. A
proxy has a trap for each of these. Such code can change what a render has made, as any function can, and the Rules of React allow it. So an instruction that can come to it is taken for a call of a
function that nobody knows.

Any object can have such code, also one that the component has written down: whoever gets it can give it a getter, or an array another iterator. So it's only out of the question for a value that is
no object. And it makes no difference for what nobody may change, such as the props.

The original expects this only of iterators, and not in all places. So with `const [a] = numbers()`, where `numbers` is a generator, it shows other things than the source.
-/

namespace ReactCompiler.Choose

/-- The operands of an instruction whose code could run, and those that such code gets. The types have to be certain. -/
def Look.hidden (t : Types) (l : Look) : List Place :=
  let all : List Place := match l with
    | .pattern _ _ _ x | .getIterator x | .getProperties x | .loadProperty x _ | .deleteProperty x _ | .update _ x | .storeContext _ _ x => [x]
    | .loadElement x y | .loadForUpdate x y _ | .deleteElement x y | .storeProperty x _ y => [x, y]
    | .storeElement x k y => [x, k, y]
    | .array args => if (spread args).isEmpty then [] else args.filterMap Arg.place?
    | .object keys members spreads _ => if spreads.isEmpty then keys else keys ++ members
    | .extend _ keys members _ => keys ++ members
    | .jsx _ _ attributes _ _ => attributes.filterMap fun (n, x) => if n.isNone then some x else none
    | .binary op x y => if op == "===" || op == "!==" then [] else [x, y]
    | .unary op x => if ["!", "typeof", "void"].contains op then [] else [x]
    | .template xs => xs
    | .call f args | .new f args => called none f args
    | .callMethod x f args => called (some x) f args
    | _ => []
  all.filter (!t.isPrimitive ·)
where
  spread (args : List Arg) : List Place := args.filterMap fun
    | .spread x => some x
    | _ => none
  /-- What React gets is React's. A function that isn't known is a call in any case. -/
  called (object : Option Place) (f : Place) (args : List Arg) : List Place := match t.signature? (t.get f) with
    | some c =>
      let effects := c.params ++ List.replicate args.length (c.rest.getD .read)
      spread args ++ if c.hook.isSome || t.isUse f then [] else object.toList ++ (args.zip effects).filterMap fun
        | (.one x, e) => if e matches .freeze then none else some x
        | _ => none
    | none => spread args

end ReactCompiler.Choose
