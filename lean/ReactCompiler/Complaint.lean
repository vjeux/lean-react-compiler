import ReactCompiler.Flow.Graph

/-!
# What the compiler has to say about a function

When React Compiler finds a mistake in a component, it says what is wrong and where, and leaves the component as it is (`CompilerError.ts`). The reasons here are its own texts, and `printed`
puts them together as it does, with the lines of the source around each place.
-/

namespace ReactCompiler

/-- What it's about (`ErrorCategory`). -/
inductive Category where
  | hooks | capitalizedCalls | staticComponents | useMemo | voidUseMemo | preserveManualMemo | memoDependencies | incompatibleLibrary | immutability | globals | refs | effectDependencies
  | effectExhaustiveDependencies | effectSetState | effectDerivationsOfState | errorBoundaries | purity | renderSetState | syntax | unsupportedSyntax | config | gating | suppression | fbt
  /-- Something that the compiler can't do yet. -/
  | todo
  /-- A mistake of the compiler itself. -/
  | invariant
deriving DecidableEq, Repr, Inhabited

def Category.heading : Category → String
  | .effectDependencies | .incompatibleLibrary | .preserveManualMemo | .unsupportedSyntax => "Compilation Skipped"
  | .todo => "Todo"
  | .invariant => "Invariant"
  | _ => "Error"

structure Complaint where
  category : Category
  reason : String
  description : Option String := none
  /-- What is said of which places. A hint has none. -/
  notes : List (Option Loc × String) := []
deriving DecidableEq, Repr, Inhabited

/-- With nothing to say about its place but the reason. -/
def Complaint.at (category : Category) (reason : String) (loc : Loc) (description : Option String := none) : Complaint := { category, reason, description, notes := [(some loc, reason)] }

/-- The place that it's about. -/
def Complaint.loc (c : Complaint) : Loc := (c.notes.findSome? (·.1)).getD {}

/-- Why a function isn't compiled. -/
abbrev Refusal := List Complaint

/-- Whether it says that the function has a mistake, and not that the compiler can't do something. -/
def Refusal.isMistake (r : Refusal) : Bool := r.any fun c => c.category != .todo && c.category != .invariant

/-- All reasons in one line. -/
def Refusal.reasons (r : Refusal) : String := "; ".intercalate (r.map (·.reason))

/-- Something has happened that shouldn't. -/
def Refusal.broken (why : String) : Refusal := [{ category := .invariant, reason := why }]

instance : MonadLift (Except String) (Except Refusal) := ⟨Except.mapError Refusal.broken⟩

/-! ## As text -/

namespace Complaint

/-- How many places a character takes in a string of JavaScript. -/
def width (c : Char) : Nat := if c.val < 0x10000 then 1 else 2

def widthOf (cs : List Char) : Nat := cs.foldl (fun n c => n + width c) 0

/-- The lines of a text, each with the number of its first character. `line` is what there is of the first one, the last character first. -/
def lines : (first : Nat) → (line : List Char) → List Char → List (Nat × List Char)
  | n, line, [] => [(n, line.reverse)]
  | n, line, '\r' :: '\n' :: cs => (n, line.reverse) :: lines (n + widthOf line + 2) [] cs
  | n, line, c :: cs =>
    if c = '\n' || c = '\r' || c = '\u2028' || c = '\u2029' then (n, line.reverse) :: lines (n + widthOf line + 1) [] cs
    else lines n (c :: line) cs

/-- The line of a character, from 1 on, and its place there, from 0 on. -/
def position (source : List (Nat × List Char)) (i : Nat) : Nat × Nat :=
  let before := source.takeWhile (·.1 ≤ i)
  (before.length, i - (before.getLast?.map Prod.fst).getD 0)

/-- The lines around a place, with marks below it (`codeFrameColumns`). When there are many of them, only the first and the last ones. -/
def frame (source : List (Nat × List Char)) (loc : Loc) (message : String) : String :=
  let ((first, column), (last, stop)) := (position source loc.start, position source loc.stop)
  let lengthOf (n : Nat) : Nat := ((source[n - 1]?).map fun l => widthOf l.2).getD 0
  let blanks (n : Nat) : String := "".pushn ' ' n
  let digits := (toString (min source.length (last + 3))).length
  let gutter (s : String) : String := " " ++ blanks (digits - s.length) ++ s ++ " |"
  let mark (n : Nat) (line : List Char) : List String :=
    let (skipped, marks) := if n = first then (column, if first = last then stop - column else lengthOf n - column) else (0, if n = last then stop + 1 else lengthOf n)
    let before := String.join ((line.take skipped).map fun c => if c = '\t' then "\t" else blanks (width c))
    [" " ++ gutter "" ++ " " ++ before ++ "".pushn '^' (max marks 1) ++ if n = last && !message.isEmpty then " " ++ message else ""]
  let shown := ((source.zipIdx 1).filter fun (_, n) => first ≤ n + 2 && n ≤ last + 3).flatMap fun ((_, line), n) =>
    let marked := first ≤ n && n ≤ last
    ((if marked then ">" else " ") ++ gutter (toString n) ++ (if line.isEmpty then "" else " " ++ .ofList line)) :: if marked then mark n line else []
  "\n".intercalate (if last < first + 10 then shown else shown.take 7 ++ [blanks (digits + 3) ++ "…"] ++ shown.drop (shown.length - 8))

/-- One complaint. Without its place a note is only its text. -/
def text (source : List (Nat × List Char)) (file : String) (c : Complaint) : String :=
  let notes := c.notes.map fun
    | (some loc, message) => if loc.stop = 0 then message else let (line, column) := position source loc.start; s!"{file}:{line}:{column}\n{frame source loc message}"
    | (none, hint) => hint
  "\n\n".intercalate ((s!"{c.category.heading}: {c.reason}" :: (c.description.map (· ++ ".")).toList) ++ notes)

end Complaint

/-- Everything that there is to say about a function of a file. -/
def Refusal.printed (source file : String) (cs : Refusal) : String :=
  s!"Found {cs.length} error{if cs.length = 1 then "" else "s"}:\n\n" ++ "\n\n".intercalate (cs.map (Complaint.text (Complaint.lines 0 [] source.toList) file))

end ReactCompiler
