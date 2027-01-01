import ReactCompiler.Choose.InferReactiveScopeVariables
import ReactCompiler.Flow.Dominators
import ReactCompiler.Flow.Live

/-!
# inferReactivePlaces

Which values can be others in the next render (`InferReactivePlaces.ts`): the props, what a hook gives, and all that comes from one of these. Values that can change together are one here. A
variable that gets a value only when such a value says so is one, too.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)

/-- A hook always gives the same one, such as the setter of a state. -/
def Types.isStable (t : Types) (x : Place) : Bool := match t.get x with
  | .function (some s) _ _ => ["BuiltInSetState", "BuiltInSetActionState", "BuiltInDispatch", "BuiltInStartTransition", "BuiltInSetOptimistic"].contains s
  | .object (some s) => s == "BuiltInUseRefId"
  | _ => false

/-- It has such a value in it, as the result of `useState`. -/
def Types.hasStable (t : Types) (x : Place) : Bool := match t.get x with
  | .object (some s) => ["BuiltInUseState", "BuiltInUseActionState", "BuiltInUseReducer", "BuiltInUseOptimistic", "BuiltInUseTransition"].contains s
  | _ => false

namespace Reactive

variable {Op Ask : Type}

/-- The variables whose value comes from such a hook without a detour, and whether it is always the same one. -/
def stable (C : Context Op Ask) (types : Types) (f : Graph.Function Op Ask) : TreeMap Nat Bool :=
  f.blocks.foldl (init := {}) fun m b => b.instrs.foldl (init := m) fun m i =>
    let fromHook (callee : Place) := match types.hook? callee with
      | some h => if ["useState", "useReducer", "useActionState", "useRef", "useTransition", "useOptimistic"].contains h then m.insert i.lvalue.id (types.isStable i.lvalue) else m
      | none => m
    let part (x : Place) := if m.contains x.id then i.writes.foldl (fun m y => if types.hasStable y then m.insert y.id false else if types.isStable y then m.insert y.id true else m) m else m
    match C.look i with
    | .call f _ | .callMethod _ f _ => fromHook f
    | .pattern _ _ _ x | .loadProperty x _ => part x
    | .store _ x y => match m[y.id]? with
      | some s => (m.insert i.lvalue.id s).insert x.id s
      | none => m
    | .load x => match m[x.id]? with
      | some s => m.insert i.lvalue.id s
      | none => m
    | _ => m

/-- All from which every run comes to `target` (`postDominatorsOf`). -/
def before (blocks : Graph.BlockMap Op Ask) (d : Graph.Function.PostDominators) (target : Nat) : TreeSet Nat :=
  let rec go : Nat → List Nat → TreeSet Nat → TreeSet Nat → TreeSet Nat
    | 0, _, _, found => found
    | _, [], _, found => found
    | n + 1, b :: rest, seen, found =>
      if seen.contains b then go n rest seen found
      else
        let preds := ((blocks[b]?).map Graph.Block.preds).getD []
        let found := preds.foldl (init := found) fun (found : TreeSet Nat) p =>
          let q := (d.next[p]?).getD p
          if q = target || found.contains q then found.insert p else found
        go n (rest ++ preds) (seen.insert b) found
  go (1 + blocks.foldl (fun n _ b => n + b.preds.length + 1) 0) [target] {} {}

/-- The variables that say whether a run comes to a block at all (`createControlDominators`). -/
def controls (f : Graph.Function Op Ask) : TreeMap Nat (List Place) :=
  let blocks := Graph.blockMap f.blocks
  let d := f.postDominators false
  f.blocks.foldl (init := {}) fun m b =>
    let all := before blocks d b.id
    let frontier := (b.id :: all.toList).foldl (init := ({} : TreeSet Nat)) fun s c => ((blocks[c]?.map Graph.Block.preds).getD []).foldl (fun s p => if all.contains p then s else s.insert p) s
    m.insert b.id (frontier.toList.flatMap fun p => match blocks[p]?.map Graph.Block.last with
      | some (.if _ x ..) | some (.branch _ x ..) => [x]
      | some (.switch _ x cases _) => x :: cases.filterMap Graph.Case.test
      | _ => [])

end Reactive

open Reactive in
/-- The variables of `f` and of those within it whose values can be others next time. `f` has the effects that `inferMutationAliasingRanges` gives each place. -/
def inferReactivePlaces {Op Ask : Type} (C : Context Op Ask) (types : Types) (inners : Inners Op Ask) (ranges : TreeMap Nat Range) (f : Graph.Function Op Ask) : TreeSet Nat :=
  let t := together C types inners ranges f
  let stable := stable C types f
  let controls := controls f
  let is (s : TreeSet Nat) (x : Place) : Bool := s.contains (t.of x.id)
  let mark (s : TreeSet Nat) (x : Place) : TreeSet Nat := s.insert (t.of x.id)
  let controlled (s : TreeSet Nat) (b : Nat) : Bool := (controls.getD b []).any (is s)
  let round (s : TreeSet Nat) : TreeSet Nat := f.blocks.foldl (init := s) fun s b =>
    let control := controlled s b.id
    let s := b.phis.foldl (init := s) fun s φ => if φ.operands.any (fun (_, x) => is s x) || φ.operands.any (fun (p, _) => controlled s p) then mark s φ.place else s
    b.instrs.foldl (init := s) fun s i =>
      let xs := reads C inners i
      let input := xs.any (is s) || match C.look i with
        | .call f _ | .callMethod _ f _ => (types.hook? f).isSome || types.isUse f
        | _ => false
      let s := if input then (writes C i).foldl (fun s x => if stable[x.id]? = some true then s else mark s x) s else s
      if input || control then
        xs.foldl (init := s) fun s x => if x.effect matches .capture | .store | .mutateMaybe | .mutateIteratorMaybe | .mutate then (if (ranges.getD x.id ⟨0, 0⟩).has i.id then mark s x else s) else s
      else s
  let rec go : Nat → TreeSet Nat → TreeSet Nat
    | 0, s => s
    | n + 1, s => let new := round s; if new.size = s.size then s else go n new
  let roots := go (f.places.length + 1) ((f.params.map (·.place)).foldl mark {})
  t.order.foldl (fun s x => if roots.contains (t.of x) then s.insert x else s) roots

end ReactCompiler.Choose
