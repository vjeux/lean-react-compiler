import ReactCompiler.Code.Codegen
import ReactCompiler.Code.Entry
import ReactCompiler.Flow.Checked

/-!
# What comes out is read again

Nobody has to trust `codegen`. The function that it wrote is made a graph again by `lower`, and the check of `Flow` compares this graph with the one that `codegen` started from. So both ends
of the compiler rest on one claim, that a graph from `lower` does what the source does (spec 002 FR3).
-/

namespace ReactCompiler

open Std (HashMap TreeMap)

/-- What the search has to know of two graphs that have nothing to do with each other: the blocks of the second one that several others go to. -/
def Graph.hintsApart {Op Ask Op' Ask' : Type} (f : Graph.Function Op Ask) (g : Graph.Function Op' Ask') : Hints (Graph.Point Op Ask) (Graph.Point Op' Ask') :=
  let gl : TreeMap Nat Nat := .ofList (g.blocks.map fun b => (b.id, b.instrs.length))
  let fb := Graph.blockMap f.blocks
  let gb := Graph.blockMap g.blocks
  let fv := f.live
  let gv := g.live
  let params := f.context.map Place.id ++ f.params.map (·.place.id)
  let params' := g.context.map Place.id ++ g.params.map (·.place.id)
  let ways : TreeMap Nat Nat := g.blocks.foldl (fun m b => b.last.successors.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m) {}
  { drops := true
    ahead := true
    head := fun q => q.begins gl && match q with | .block b _ _ => ways.getD b 0 > 1 | .lost => true
    key := fun q => match q with | .block b _ _ => b | .lost => 0
    live := fun p q => ((Graph.Function.liveAt fb fv p).contains, (Graph.Function.liveAt gb gv q).contains)
    unset := (f.live.getD f.entry {}).toList.filter (!params.contains ·)
    unset' := (g.live.getD g.entry {}).toList.filter (!params'.contains ·)
    fuel := 2 * (f.size + g.size) + 10 }

namespace Graph

/-- The second graph does what the first one does, though they weren't made from each other. `role` says what the instructions are for the rules of React. -/
def agreesApart {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) (f g : Graph.Function Op Ask) (role : Action Op → Rules.Role := fun _ => .computes) : Except String Unit :=
  match Search.plan N f.chart g.chart (hintsApart f g) with
  | .ok plan => if plan.holds N f.chart g.chart (Point.role role) (Point.role role) then .ok () else .error "the check says no"
  | .error (why, _) => .error why

theorem agreesApart_agrees {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] (N : Known M) {f g : Graph.Function M.Op M.Ask} {role : Action M.Op → Rules.Role}
    (h : agreesApart N.toKnows f g role = .ok ()) : Agrees N (F := form M) (G := form M) (At.role role) (At.role role) f g := by
  unfold agreesApart at h
  split at h
  · split at h
    · rename_i hp; exact .checked f.draws g.draws (f.draws_roles role) (g.draws_roles role) _ hp
    · cases h
  · cases h

end Graph

namespace Code

/-- The functions within one, in the order in which they are made. `fuel` says how deep they can be. -/
def functionsIn (fs : List (Fn × Graph.Function Op Ask)) : Nat → Fn → List Fn
  | 0, _ => []
  | fuel + 1, f => match fs.lookup f with
    | none => []
    | some g => g.blocks.flatMap fun b => b.instrs.flatMap fun i => match i.action with
      | .op (.function h _) .. | .op (.objectMethod h _) .. => h :: functionsIn fs fuel h
      | _ => []

/-- With other numbers for the functions. -/
def renumber (map : HashMap Fn Fn) (g : Graph.Function Op Ask) : Graph.Function Op Ask :=
  let op : Op → Op
    | .function h s => .function (map.getD h h) s
    | .objectMethod h s => .objectMethod (map.getD h h) s
    | o => o
  { g with blocks := g.blocks.map fun b => { b with instrs := b.instrs.map fun i => { i with action := match i.action with
    | .op o args kind targets => .op (op o) args kind targets
    | a => a } } }

end Code

end ReactCompiler
