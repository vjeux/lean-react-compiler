import ReactCompiler.Flow.Draw

/-!
# Functions in two forms

After some passes a function is a tree, and one that couldn't become one is still a graph. Both are functions of the same program, and can call each other.
-/

namespace ReactCompiler

variable {M : Meaning}

/-- The same turn, with the place written in another way. -/
def Turn.map {A B : Type} (k : A → B) : Turn M A → Turn M B
  | .goes p => .goes (k p)
  | .runs op vs => .runs op vs
  | .ends e => .ends e
  | .stops => .stops

/-- Each function is written in one of two forms. -/
def Form.either (F G : Form M) : Form M where
  Body := F.Body ⊕ G.Body
  Place := F.Place ⊕ G.Place
  enter
    | .inl b, vs => .inl (F.enter b vs)
    | .inr b, vs => .inr (G.enter b vs)
  turn
    | .inl b, .inl p => (F.turn b p).map .inl
    | .inr b, .inr p => (G.turn b p).map .inr
    | _, _ => .stops
  after
    | .inl b, .inl p, e => .inl (F.after b p e)
    | .inr b, .inr p, e => .inr (G.after b p e)
    | _, p, _ => p
  map k
    | .inl p => .inl (F.map k p)
    | .inr p => .inr (G.map k p)

theorem Form.either_maps {F G : Form M} (hF : F.Maps) (hG : G.Maps) : (F.either G).Maps
  | .inl p => congrArg Sum.inl (hF p)
  | .inr p => congrArg Sum.inr (hG p)

theorem Turn.Alike.map_left {A B C : Type} {R : A → C → Prop} {S : B → C → Prop} (k : A → B) (hk : ∀ {p q}, R p q → S (k p) q) {t : Turn M A} {u : Turn M C} (h : Turn.Alike R t u) :
    Turn.Alike S (t.map k) u := by
  cases h with
  | goes h => exact .goes (hk h)
  | runs => exact .runs
  | ends => exact .ends
  | stops => exact .stops

namespace Chart.Draws
variable {P : Type} {c : Chart M.Op M.Ask P} {F G : Form M}

/-- The chart of a function shows it in both forms, too. -/
def inl {a : F.Body} (h : c.Draws a) : c.Draws (F := F.either G) (.inl a) where
  At p q := match p with
    | .inl p => h.At p q
    | .inr _ => False
  enter vs := h.enter vs
  turn {p _} hp := match p, hp with
    | .inl _, hp => (h.turn hp).map_left Sum.inl id
  after {p _ _ _} hp ht e := match p, hp with
    | .inl _, hp => h.after hp ht e
  map {p _} k hp := match p, hp with
    | .inl _, hp => h.map k hp

def inr {b : G.Body} (h : c.Draws b) : c.Draws (F := F.either G) (.inr b) where
  At p q := match p with
    | .inl _ => False
    | .inr p => h.At p q
  enter vs := h.enter vs
  turn {p _} hp := match p, hp with
    | .inr _, hp => (h.turn hp).map_left Sum.inr id
  after {p _ _ _} hp ht e := match p, hp with
    | .inr _, hp => h.after hp ht e
  map {p _} k hp := match p, hp with
    | .inr _, hp => h.map k hp

theorem inl_roles {a : F.Body} {h : c.Draws a} {r : P → Rules.Role} {role : F.Place → Rules.Role} {role' : G.Place → Rules.Role} (hr : h.Roles r role) :
    (h.inl (G := G)).Roles r (Sum.elim role role') := fun {p _} hp => match p, hp with
  | .inl _, hp => hr hp

theorem inr_roles {b : G.Body} {h : c.Draws b} {r : P → Rules.Role} {role : F.Place → Rules.Role} {role' : G.Place → Rules.Role} (hr : h.Roles r role') :
    (h.inr (F := F)).Roles r (Sum.elim role role') := fun {p _} hp => match p, hp with
  | .inr _, hp => hr hp

end Chart.Draws

end ReactCompiler
