import ReactCompiler.Compile

/-!
# Wrong blocks of JavaScript

The examples of what the check of the blocks refuses are in a small language (`ReactCompiler.Small.Examples`). Here are those that are about an instruction of JavaScript: what it does isn't what it
looks like.
-/

namespace ReactCompiler.Code.Wrong

open Tree

def v (id : Nat) : Place := { id }

def i (x : Nat) (o : Op) (args : List Nat := []) (targets : List Nat := []) : Graph.Instr Op := { id := x, lvalue := v x, action := .op o (args.map v) .const (targets.map v) }

/-- `const [first] = f(); return first`. -/
def takes (f : Global) : Graph.Function Op Ask where
  returns := v 5
  entry := 0
  blocks := [{ id := 0, instrs := [i 1 (.loadGlobal f false), i 2 (.call []) [1], i 3 (.destructure (.array [.one])) [2] [4]], last := .return .explicit (v 4), lastId := 4 }]

/-- What its instructions are for the rules of React. -/
def role (f : Global) (a : Action Op) : Option Rules.Role := (passes {} (fun _ => none) [(0, takes f)]).toOption.map (·.role a)

def call : Action Op := .op (.call []) [v 1] .const
def pattern : Action Op := .op (.destructure (.array [.one])) [v 2] .const [v 4]

def instrs (f : Global) : List (Instr Op Ask) :=
  [{ lvalue := some (v 1), value := .action (.op (.loadGlobal f false) [] .const) }, { lvalue := some (v 2), value := .action call }, { lvalue := none, value := .action pattern }]

/-- The block has the first `n` instructions. -/
def remembers (f : Global) (n : Nat) : Function Op Ask where
  body := .scope { id := 2 } ((instrs f).take n |>.map .instr) :: ((instrs f).drop n |>.map .instr) ++ [.terminal (.return (v 4)) none]

/-- Whether the check accepts the function with this block, by what `r` says of its instructions. -/
def accepts (r : Action Op → Rules.Role) (f : Function Op Ask) : Bool := let (f, G) := Blocks.complete r f; Blocks.check r G f

/-- `function* numbers() { yield 1 }`: a generator is its own iterator, and nothing is left in it after the pattern. When only the call is remembered, the second render gets `undefined`. -/
def numbers : Global := .moduleLocal "numbers"

#guard role numbers pattern = some .calls
#guard !accepts (fun a => (role numbers a).getD .calls) (remembers numbers 2)
-- a pattern that only looks at what it gets
#guard accepts (fun a => if a = pattern then .reads else (role numbers a).getD .calls) (remembers numbers 2)
-- with the pattern in the block
#guard accepts (fun a => (role numbers a).getD .calls) (remembers numbers 3)

/-- Nobody may change what a hook has given, and `useState` gives an array. -/
def useState : Global := .importSpecifier "useState" "react" "useState"

#guard role useState pattern = some .reads
#guard role (.global "useNames") pattern = some .reads

end ReactCompiler.Code.Wrong
