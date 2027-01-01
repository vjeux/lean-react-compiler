import ReactCompiler.Choose.InferMutationAliasingRanges

/-!
# What the validations look at

React refuses nothing by itself: a component that changes its props or reads a ref while it renders just shows the wrong thing at times. React Compiler looks for such mistakes, and when it finds
one, it leaves the component alone and says what is wrong (`Validation/`). The passes in this directory do the same, each with the name that it has there.

They look at a function after `inferMutationAliasingRanges`, when it's known what each instruction does with its values. They only make messages. So nobody has to trust them, and nothing is
proved of them: a mistake that they miss is a rule of React that the program breaks, and `Compiled.safe` is about the programs that keep them.
-/

namespace ReactCompiler.Validate

open Std (TreeMap TreeSet)
open Choose

/-- What is known of a function and of those within it. -/
structure Analysis (Op Ask : Type) where
  config : Config
  context : Context Op Ask
  types : Types
  inners : Inners Op Ask

variable {Op Ask : Type}

namespace Analysis

def look (A : Analysis Op Ask) (i : Graph.Instr Op) : Look := A.context.look i

/-- The variables that an instruction reads, and for a function those that it captures. -/
def reads (A : Analysis Op Ask) (i : Graph.Instr Op) : List Place := Choose.reads A.context A.inners i

/-- And for an element also those in the objects that are made only for it. `doings` are the effects of the instructions. -/
def uses (A : Analysis Op Ask) (doings : Doings) (i : Graph.Instr Op) : List Place :=
  let own := A.reads i
  own ++ (doings.get i).filterMap fun
    | .freeze x _ false => if own.any (·.id = x.id) then none else some { x with effect := .freeze }
    | _ => none

def writes (A : Analysis Op Ask) (i : Graph.Instr Op) : List Place := Choose.writes A.context i

/-- The name of a variable in the source, or something else for one that has none there. -/
def called (A : Analysis Op Ask) (x : Place) (other : String) : String := Effects.called A.context x other

end Analysis

end ReactCompiler.Validate
