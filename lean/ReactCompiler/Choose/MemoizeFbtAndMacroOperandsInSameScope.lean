import ReactCompiler.Choose.InferMutationAliasingEffects

/-!
# memoizeFbtAndMacroOperandsInSameScope

`fbt` is a function that another compiler looks at, and it wants its arguments written out where it's called. So all that is made for a call of it goes into the scope of the call
(`MemoizeFbtAndMacroOperandsInSameScope.ts`). The same goes for the functions that one names in `Config.macros`.
-/

namespace ReactCompiler.Choose

open Std (TreeMap)

inductive Macro where
  /-- Only the arguments themselves have to be written out. -/
  | shallow
  /-- And all that is in them. -/
  | transitive
  /-- The same. Its properties, such as `fbt.param`, are shallow, but for `enum`. -/
  | fbt
deriving DecidableEq

def Macro.property : Macro → String → Macro
  | .fbt, n => if n == "enum" then .fbt else .shallow
  | m, _ => m

def Macro.named? (config : Config) (name : String) : Option Macro :=
  if ["fbt", "fbs", "fbt:enum", "fbs:enum"].contains name then some .fbt
  else if ["fbt:param", "fbs:param", "fbt:plural", "fbs:plural"].contains name then some .shallow
  else if config.macros.contains name then some .transitive
  else none

/-- `ranges` are those of the variables that were in no scope at first. -/
def memoizeFbtAndMacroOperandsInSameScope {Op Ask : Type} (config : Config) (C : Context Op Ask) (inners : Inners Op Ask) (ranges : TreeMap Nat Range) (f : Graph.Function Op Ask) (s : Scopes) : Scopes :=
  let tags : TreeMap Nat Macro := f.blocks.foldl (init := {}) fun m b => b.instrs.foldl (init := m) fun m i =>
    let note : Option Macro → TreeMap Nat Macro
      | some k => m.insert i.lvalue.id k
      | none => m
    match C.look i with
    | .primitive (some text) => note (Macro.named? config text)
    | .loadGlobal b => note (Macro.named? config b.name)
    | .loadProperty x (.name n) => note (m[x.id]?.map (·.property n))
    | _ => m
  -- puts a value into the scope, which begins where the value does
  let move (c : Nat) (k : Macro) : TreeMap Nat Macro × Scopes → Place → TreeMap Nat Macro × Scopes := fun (tags, s) x =>
    let r := (s.origin[x.id]?.bind (s.ranges[·]?)).getD (ranges.getD x.id ⟨0, 0⟩)
    (tags.insert x.id k, { s with of := s.of.insert x.id c, ranges := s.ranges.modify c fun q => if r.first = 0 then q else { q with first := min q.first r.first } })
  (f.blocks.foldr (init := (tags, s)) fun b acc =>
    let acc := b.instrs.foldr (init := acc) fun i (tags, s) =>
      let look := C.look i
      let macro? : Option Macro := match look with
        | .declareContext .. | .declare .. | .pattern .. | .loadContext _ | .load _ | .update .. | .updateContext _ | .storeContext .. | .store .. => none
        | .call f _ | .callMethod _ f _ => tags[f.id]? <|> tags[i.lvalue.id]?
        | .jsx (some tag) _ _ _ => tags[tag.id]? <|> tags[i.lvalue.id]?
        | .jsx none name _ _ => Macro.named? config name <|> tags[i.lvalue.id]?
        | _ => tags[i.lvalue.id]?
      match macro?, s.of[i.lvalue.id]? with
      | some .shallow, _ | none, _ | _, none => (tags, s)
      | some k, some c => (reads C inners i).foldl (move c k) (tags, s)
    b.phis.foldl (init := acc) fun (tags, s) φ => match tags[φ.place.id]?, s.of[φ.place.id]? with
      | some .shallow, _ | none, _ | _, none => (tags, s)
      | some k, some c => (φ.operands.map Prod.snd).foldl (move c k) (tags, s)).2

end ReactCompiler.Choose
