import Tests.Original.Flow
import ReactCompiler.Validate.Mistakes

/-!
# What the compiler says of a function with a mistake

The same complaints as the original's, each with its text and its places, in the same order.
-/

namespace Tests.Original

open ReactCompiler ReactCompiler.Choose

/-- The pass that finds it, when there is one here. -/
def finder (c : Complaint) : Option String := match c.category with
  | .hooks => some "validateHooksUsage"
  | .capitalizedCalls => some "validateNoCapitalizedCalls"
  | .refs => some "validateNoRefAccessInRender"
  | .renderSetState => some "validateNoSetStateInRender"
  | .memoDependencies | .effectExhaustiveDependencies => some "validateExhaustiveDependencies"
  | .errorBoundaries => some "validateNoJSXInTryStatement"
  | .staticComponents => some "validateStaticComponents"
  | .globals | .purity => some "inferMutationAliasingRanges"
  | .immutability =>
    if c.reason.startsWith "Cannot reassign variable" then some "validateLocalsNotReassignedAfterRender"
    else if c.reason = "Cannot modify local variables after render completes" then some "validateNoFreezingKnownMutableFunctions"
    else some "inferMutationAliasingRanges"
  | _ => none

def complaintText (c : Complaint) : String :=
  s!"{c.category.heading}: {c.reason}. {c.description.getD ""} " ++ "; ".intercalate (c.notes.map fun (l, s) => (match l with | some l => s!"{l.start}-{l.stop} " | none => "") ++ s)

def sameComplaints : List Complaint → List Complaint → Except String Unit
  | a :: as, b :: bs => if a = b then sameComplaints as bs else .error s!"{complaintText a}, and {complaintText b} there"
  | a :: _, [] => .error s!"{complaintText a}, and nothing there"
  | [], b :: _ => .error s!"nothing, and {complaintText b} there"
  | [], [] => .ok ()

def difference : List String → List String → String
  | a :: as, b :: bs => if a = b then difference as bs else s!"{a}, and {b} there"
  | [], b :: _ => s!"nothing, and {b} there"
  | a :: _, [] => s!"{a}, and nothing there"
  | [], [] => ""

/-- Counts the functions of which one of the two says something. -/
def sayings (file : String) (names : List String) (ours theirs : List Complaint) (c : Counts) : Counts := names.foldl (init := c) fun c name =>
  let (a, b) := (ours.filter (finder · = some name), theirs.filter (finder · = some name))
  if a.isEmpty && b.isEmpty then c else c.note s!"what {name} says" file (sameComplaints a b)

/-- Something has stopped the original, so that it says only that. -/
def isStopped (theirs : List Complaint) : Bool := theirs.any fun c => c.category matches .invariant | .incompatibleLibrary

/-- One mark below each line that is marked as a whole. There are as many as the line is long, and Babel 7 takes the length of another line. -/
def shortened (text : String) : String := "\n".intercalate ((text.splitOn "\n").map fun l => match l.splitOn "| ^" with
  | [before, marks] => if marks.all (· == '^') then before ++ "| ^" else l
  | _ => l)

/-- The whole text for somebody who has made a mistake, with the original's complaints. Some of these it writes only into its log, and it leaves out what has no place. -/
def printed (name : String) (f : File) (c : Counts) : Counts := match f.printed, f.functions.find? (!·.2.isEmpty) with
  | some (source, file, expected), some (_, says) =>
    let says := (says.filter (·.category ≠ .voidUseMemo)).map fun c => { c with notes := c.notes.filter fun (l, _) => l.all (·.stop ≠ 0) }
    let (ours, theirs) := (shortened (Refusal.printed source file says), shortened expected)
    c.note "the text of a mistake" name (if ours = theirs then .ok () else .error (difference (ours.splitOn "\n") (theirs.splitOn "\n")))
  | _, _ => c

end Tests.Original
