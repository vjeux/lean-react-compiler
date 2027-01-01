import ReactCompiler.Choose.InferMutationAliasingRanges
import ReactCompiler.Choose.InferReactiveScopeVariables
import ReactCompiler.Flow.DeadCodeElimination

/-!
# analyseFunctions

What is known of the functions within a function, before that one is looked at (`AnalyseFunctions.ts`): what a call of each does with the values that it captures and with its arguments.
-/

namespace ReactCompiler.Choose

open Std (TreeMap TreeSet)

/-- The values that a function can change, or put somewhere. -/
def Fx.touches : Fx → Option Place
  | .assign x _ | .alias x _ | .capture x _ | .createFrom x _ | .maybeAlias x _ | .mutate _ _ x _ => some x
  | _ => none

/-- The functions within it capture only what they use. This is a copy to look at, since whoever makes a function gives a value for each variable that it captures. -/
def _root_.ReactCompiler.Graph.Function.withUsed {Op Ask : Type} (C : Context Op Ask) (inners : Inners Op Ask) (f : Graph.Function Op Ask) : Graph.Function Op Ask :=
  { f with blocks := f.blocks.map fun b => { b with instrs := b.instrs.map fun i => match C.look i, i.action with
      | .function _, .op o _ k ys | .objectMethod _, .op o _ k ys => { i with action := .op o (reads C inners i) k ys }
      | _, _ => i } }

/-- The functions within `f`, each after those within it. -/
partial def analyseFunctions {Op Ask : Type} (config : Config) (C : Context Op Ask) (types : Types) (f : Graph.Function Op Ask) (inners : Inners Op Ask) (next : Nat) : Except Refusal (Inners Op Ask × Nat) := do
  let mut inners := inners
  let mut next := next
  for b in f.blocks do
    for i in b.instrs do
      let some n := (match C.look i with
        | .function n | .objectMethod n => some n
        | _ => none) | continue
      let some g := C.function n | throw (Refusal.broken s!"the function {n} isn't there")
      (inners, next) ← analyseFunctions config C types g inners next
      let (effects, more, k) ← inferMutationAliasingEffects config C types true next inners g
      inners := more
      next := k
      let g := (g.withUsed C inners).deadCodeElimination C.idle fun d => (C.name d).isSome
      let { graph := g, ranges, calls, .. } := inferMutationAliasingRanges C types inners true effects {} g
      let s ← inferReactiveScopeVariables C types inners ranges 0 g
      let ranges := s.of.foldl (init := ranges) fun m x c => match s.ranges[c]? with
        | some r => m.insert x r
        | none => m
      let touched : TreeSet Nat := .ofList ((calls.filterMap Fx.touches).map Place.id)
      let used : TreeSet Nat := .ofList (g.blocks.flatMap fun b => b.phis.flatMap (fun φ => φ.operands.map (·.2.id)) ++ b.instrs.flatMap (fun i => (i.writes ++ i.action.reads).map Place.id) ++ b.last.variables.map Place.id)
      let context := (g.context.filter fun x => used.contains x.id).map fun x => { x with effect := if touched.contains x.id || x.effect = .capture then .capture else .read }
      inners := inners.insert n { graph := { g with context }, context, doings := effects, effects := calls, ranges }
  return (inners, next)

end ReactCompiler.Choose
