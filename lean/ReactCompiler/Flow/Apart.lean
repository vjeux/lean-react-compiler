import ReactCompiler.Flow.Trees

/-!
# Two functions that weren't made from each other

The text that comes out of the compiler is read again and made a graph. That graph has nothing in common with the tree from which the text was written, neither numbers of variables nor blocks.
The check compares the two all the same.
-/

namespace ReactCompiler

open Std (TreeMap)
open Rules (Role)

/-- What the search has to know of a tree and a graph that have nothing to do with each other: the blocks of the graph that several others go to, and the variables that matter there. -/
def Tree.hintsApart {Op Ask Op' Ask' : Type} (f : Tree.Function Op Ask) (g : Graph.Function Op' Ask') : Hints (Tree.Point Op Ask) (Graph.Point Op' Ask') :=
  let lengths : TreeMap Nat Nat := .ofList (g.blocks.map fun b => (b.id, b.instrs.length))
  let blocks := Graph.blockMap g.blocks
  let live := g.live
  let ways : TreeMap Nat Nat := g.blocks.foldl (fun m b => b.last.successors.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m) {}
  { drops := true
    ahead := true
    head := fun q => q.begins lengths && match q with | .block b _ _ => ways.getD b 0 > 1 | .lost => true
    key := fun q => match q with | .block b _ _ => b | .lost => 0
    live := fun _ q => (fun _ => true, (Graph.Function.liveAt blocks live q).contains)
    unset := f.keys.toList
    unset' := (live.getD g.entry {}).toList
    fuel := 4 * ((Tree.Stmt.allPlaces f.body).length + g.size) + 50 }

namespace Tree

/-- The graph does what the tree does, though it wasn't made from it. -/
def agreesApart {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) (f : Function Op Ask) (g : Graph.Function Op Ask) (role : Action Op → Role := fun _ => .computes) : Bool :=
  match Search.plan N f.chart g.chart (hintsApart f g) with
  | .ok plan => plan.holds N f.chart g.chart (Point.role role) (Graph.Point.role role)
  | .error _ => false

/-- Where it says no. -/
def whyApart {Op Ask : Type} [DecidableEq Op] [DecidableEq Ask] (N : Knows Op Ask) (f : Function Op Ask) (g : Graph.Function Op Ask) : String := match Search.plan N f.chart g.chart (hintsApart f g) with
  | .ok _ => "the check says no"
  | .error (why, _) => why

theorem agreesApart_agrees {M : Meaning} [DecidableEq M.Op] [DecidableEq M.Ask] {N : Known M} {f : Function M.Op M.Ask} {g : Graph.Function M.Op M.Ask} {role : Action M.Op → Role}
    (h : agreesApart N.toKnows f g role = true) : Agrees N (F := form M) (G := Graph.form M) (At.role role) (Graph.At.role role) f g := by
  unfold agreesApart at h
  split at h
  · exact .checked f.draws g.draws (f.draws_roles role) (g.draws_roles role) _ h
  · cases h

end Tree

end ReactCompiler
