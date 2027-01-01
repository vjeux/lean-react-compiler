import ReactCompiler.Blocks.Again
import ReactCompiler.Blocks.Remember

/-!
# What has to hold of a program's blocks

`Fine` says what the runs of a program have to be like, so that its blocks can be skipped:

- In a block, instructions look only at objects that nobody changes any more, and at those that the block has made (`Fine.sees`).
- Nobody changes what a block has made once it has ended (`Fine.made`).
- A block gets from outside only its dependencies, and what is the same each time (`Fine.same`), and everything that comes of it is in its outputs (`Fine.outputs`).

It speaks of the runs of the source in which a block's objects may be replaced by those of an earlier run of the same block, since that is what the output does. How one finds out
whether a program is fine is another matter (`ReactCompiler.Blocks.check`).
-/

namespace ReactCompiler.Blocks

open Tree

variable {M : Meaning}

/-! ## The runs in which blocks are replaced -/

/-- The run of a block, from its beginning to its end. -/
structure Ran (M : Meaning) where
  f : M.Fn
  scope : Scope M.Ask
  body : List (Stmt M.Op M.Ask)
  /-- The world that the call of `f` began in. -/
  call : M.World
  vars : Vars M
  world : M.World
  vars' : Vars M
  world' : M.World

/-- The body of a block as if it were a function of its own: at its beginning, and at its end. -/
def bodyStart (f : M.Fn) (body : List (Stmt M.Op M.Ask)) (vars : Vars M) (w : M.World) : Conf (Tree.form M) := ⟨.function f (.inside (.stmts body) [] vars) w, []⟩
def bodyEnd (f : M.Fn) (vars : Vars M) (w : M.World) : Conf (Tree.form M) := ⟨.function f (.inside (.stmts []) [] vars) w, []⟩

/-- What is around the body of a block in its function. -/
def frames (s : Scope M.Ask) (rest : List (Stmt M.Op M.Ask)) (around : List (Frame M.Op M.Ask)) : List (Frame M.Op M.Ask) := .scope s :: .stmts rest :: around

/-- A function that is at the beginning of a block, and at its end. -/
def begins (f : M.Fn) (s : Scope M.Ask) (body rest : List (Stmt M.Op M.Ask)) (around : List (Frame M.Op M.Ask)) (vars : Vars M) (w : M.World) (below : List (Layer (Tree.form M))) :
    Conf (Tree.form M) := ⟨.function f (.inside (.stmts (.scope s body :: rest)) around vars) w, below⟩
def ends (f : M.Fn) (s : Scope M.Ask) (rest : List (Stmt M.Op M.Ask)) (around : List (Frame M.Op M.Ask)) (vars : Vars M) (w : M.World) (below : List (Layer (Tree.form M))) :
    Conf (Tree.form M) := ⟨.function f (.inside (.stmts []) (frames s rest around) vars) w, below⟩

section
variable (mem : Memory M) (P : Program (Tree.form M))

/-- A run of the source, with what a run with reuse remembers, and the blocks that have run. -/
abbrev Track := (Conf (Tree.form M) × Past mem) × List (Ran M)

/-- So many steps as they are written. -/
inductive Goes : Nat → Conf (Tree.form M) × Past mem → Conf (Tree.form M) × Past mem → Prop where
  | here {x} : Goes 0 x x
  | next {n c o c' y} (h : step P c = .next c') (hr : Goes n (c', o.after P c) y) : Goes (n + 1) (c, o) y

variable {mem}

/-- What was there in both, or made in both. -/
def Ran.New (mem : Memory M) (r : Ran M) : mem.Ref → Prop := mem.New r.world r.world'


/-- One step of a run of the source in which a block's objects can be replaced by those of an earlier run of the block. -/
inductive Move : Track mem → Track mem → Prop where
  | step {c o ℓ c'} (h : step P c = .next c') : Move ((c, o), ℓ) ((c', o.after P c), ℓ)
  | gets {c o ℓ c' g k x} (h : step P c = .needs g k) (hx : k x = some c') : Move ((c, o), ℓ) ((c', o), ℓ)
  /-- A whole block, and nothing is replaced. -/
  | block {f s body rest around vars w below o ℓ c cs n vars' w' o'} (hc : o.calls = c :: cs) (hr : Steps P n (bodyStart f body vars w) (bodyEnd f vars' w'))
      (ho : Goes mem P (n + 1) (begins f s body rest around vars w below, o) (ends f s rest around vars' w' below, o')) :
      Move ((begins f s body rest around vars w below, o), ℓ) ((ends f s rest around vars' w' below, o'), ℓ ++ [⟨f, s, body, c.began, vars, w, vars', w'⟩])
  /-- A whole block, and then all that it has made is replaced by what an earlier run of it has made. -/
  | replaced {f s body rest around vars w below o ℓ c cs n vars' w' o' σ r} (hc : o'.calls = c :: cs) (hr : Steps P n (bodyStart f body vars w) (bodyEnd f vars' w'))
      (ho : Goes mem P (n + 1) (begins f s body rest around vars w below, o) (ends f s rest around vars' w' below, o'))
      (h : o'.Replaces σ c f w' w') (hl : r ∈ ℓ) (hf : r.f = f) (hs : r.scope = s) (hσ : ∀ t, σ t ≠ t → mem.New w w' t ∧ r.New mem (σ t)) :
      Move ((begins f s body rest around vars w below, o), ℓ) ((ends f s rest around (vars'.map (mem.onValue σ)) w' (below.map (·.on mem σ)), o'.with σ c cs), ℓ)

/-- What can come later in such a run. -/
inductive Later : Track mem → Track mem → Prop where
  | here {x} : Later x x
  | more {x y z} (h : Later x y) (hm : Move P y z) : Later x z

theorem Later.trans {x y z : Track mem} (h : Later P x y) (h' : Later P y z) : Later P x z := by
  induction h' with
  | here => exact h
  | more _ hm ih => exact ih.more hm

/-- The world of a state. -/
abbrev Track.world (x : Track mem) : M.World := x.1.1.world mem

/-- Nobody changes the object from here on. -/
def Steady (x : Track mem) (r : mem.Ref) : Prop := ∀ y, Later P x y → mem.cell y.world r = mem.cell x.world r

theorem Steady.later {x y : Track mem} {r : mem.Ref} (h : Steady P x r) (hl : Later P x y) : Steady P y r := fun z hz => (h z (hl.trans P hz)).trans (h y hl).symm

/-! ## Fine programs -/

/-- The variables that a block reads, in its body or at its end. -/
def blockReads (s : Scope M.Ask) (body : List (Stmt M.Op M.Ask)) : List Nat := stmtsReads body ++ scopeReads s

/-- The variables that decide whether a block runs again. -/
def dependsOn (s : Scope M.Ask) : List Nat := s.dependencies.map (·.place.decl)


/-- What has to hold of a program that is used by `g`, so that its blocks can be skipped. -/
structure Fine (F : Footing mem) (near : M.World → M.World → Prop) (g : M.Going) : Prop where
  /-- The instructions of a block look only at objects that nobody changes any more, and at what the block has made. -/
  sees : ∀ {f s body rest around vars w below o ℓ n c g'}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) →
    Steps P n (bodyStart f body vars w) c → c.now = .instr g' →
    F.sees (with_ mem (fun r => mem.Has w r ∧ Steady P ((begins f s body rest around vars w below, o), ℓ) r) w (c.world mem)) g'
  /-- A block calls no function that has blocks of its own. -/
  calls : ∀ {f s body rest around vars w below o ℓ n c g' h vs u}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) →
    Steps P n (bodyStart f body vars w) c → c.now = .instr g' → M.step g' = .calls h vs u → stmtsBlocks (P h).body = []
  /-- A block waits for nothing from outside. -/
  asks : ∀ {f s body rest around vars w below o ℓ n c g' k}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) →
    Steps P n (bodyStart f body vars w) c → c.now = .instr g' → M.step g' ≠ .needs k
  /-- After a block, what it has made stays as it is, and whoever was running before it is running again. -/
  made : ∀ {f s body rest around vars w below o ℓ c cs n vars' w' o'}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) →
    o.calls = c :: cs → Steps P n (bodyStart f body vars w) (bodyEnd f vars' w') →
    Goes mem P (n + 1) (begins f s body rest around vars w below, o) (ends f s rest around vars' w' below, o') →
    (∀ t, mem.New w w' t → Steady P ((ends f s rest around vars' w' below, o'), ℓ ++ [⟨f, s, body, c.began, vars, w, vars', w'⟩]) t) ∧ mem.rest w' = mem.rest w
  /-- What a block reads and didn't get as a dependency is the same each time, and so is who is running. -/
  same : ∀ {f s body rest around vars w below o ℓ c cs r}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) → o.calls = c :: cs →
    r ∈ ℓ → r.f = f → r.scope = s → (near r.call c.began ∨ r.call = c.began) → (∀ x ∈ dependsOn s, r.vars x = vars x) →
    (∀ x ∈ blockReads s body, r.vars x = vars x) ∧ F.meets id (mem.rest r.world) (mem.rest w)
  /-- Its dependencies are variables that it doesn't write, and the variables that it writes and that are read after it are its outputs. -/
  code : ∀ {f s body rest around vars w below o ℓ}, Later P ((⟨.instr g, []⟩, .none mem), []) ((begins f s body rest around vars w below, o), ℓ) →
    (∀ d ∈ s.dependencies, d.path = [] ∧ d.place.decl ∉ stmtsWrites body) ∧ ∀ x ∈ framesReads (frames s rest around), x ∈ stmtsWrites body → x ∈ outputs s

end

end ReactCompiler.Blocks
