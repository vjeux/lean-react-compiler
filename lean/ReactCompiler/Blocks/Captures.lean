import ReactCompiler.Blocks.Layers

/-!
# What an instruction is when it gets an object of this render

The check takes some instructions for something else when they get an object that this render has made (`roleHere`): a function that captures one has it in it, as `{ a }` has, and whoever looks at
one can run code that changes it. The rules say less of an instruction then, so a program that keeps them keeps them that way, too (`Kept.here`).
-/

namespace ReactCompiler.Rules

/-- What an instruction is, and what the check can take it for. -/
inductive Role.Here : Role → Role → Prop where
  | same {r} : Here r r
  | closes : Here .closes .captures
  | reads : Here .reads .calls
  | computes : Here .computes .converts

section
variable {M : Meaning} {F : Form M} {mem : Memory M} {P : Program F} {role role' : M.Fn → F.Place → Role} (h : ∀ f p, (role f p).Here (role' f p))
include h

theorem told_here {g : M.Going} {x : State (F := F) mem} {ns : List (Note mem F)} : Told P role' g x ns ↔ Told P role g x ns := by
  have done_ (n : Note mem F) (x : State (F := F) mem) : n.done role' x = n.done role x := by
    unfold Note.done
    split
    · rfl
    · next p vs y _ =>
      have := h n.fn p
      generalize role n.fn p = r, role' n.fn p = r' at this
      cases this <;> rfl
  have notes_ (x x' : State (F := F) mem) (ns : List (Note mem F)) : notes P role' x x' ns = notes P role x x' ns := by
    unfold notes
    simp only [done_]
  constructor
  · intro hT
    induction hT with
    | start => exact .start
    | writes _ hs hk ih => rw [notes_]; exact .writes ih hs hk
    | reuses _ hc hs ih => exact .reuses ih hc hs
  · intro hT
    induction hT with
    | start => exact .start
    | writes _ hs hk ih => rw [← notes_]; exact .writes ih hs hk
    | reuses _ hc hs ih => exact .reuses ih hc hs

/-- A program keeps the rules, too, when the check takes its instructions for what they can be. -/
theorem Kept.here {A : Footing mem} {render : M.Fn → Bool} {R : React M} {g : M.Going} (K : Kept P role A render R g) : Kept P role' A render R g := by
  have works {x ns n p vs y} (w : Works mem P role' render g x ns n p vs y) : Works mem P role render g x ns n p vs y := by
    refine ⟨(told_here h).1 w.told, w.note, w.render, w.now, ?_⟩
    have := w.noHook
    have hh := h n.fn p
    generalize role n.fn p = r, role' n.fn p = r' at this hh
    cases hh <;> first | exact this | rfl
  intro r
  cases r with
  | looks => exact fun w hn => K .looks (works w) hn
  | quiet =>
    intro x ns n p vs y c w hr hs t ht hne
    have hq := fun hr => K .quiet (works w) hr hs t ht hne
    have hh := h n.fn p
    generalize role n.fn p = r, role' n.fn p = r' at hr hh hq ⊢
    cases hh with
    | same => exact hq hr
    | closes => exact hq rfl
    | reads | computes => cases hr
  | computes =>
    intro x ns n p vs y g' v w' w hr
    refine K .computes (works w) ?_
    have hh := h n.fn p
    generalize role n.fn p = r, role' n.fn p = r' at hr hh ⊢
    cases hh with
    | same => exact hr
    | computes => exact .inl rfl
    | closes | reads => exact hr.elim nofun (·.elim nofun nofun)

  | closes =>
    intro x ns n p vs y g' v w' w hr
    refine K .closes (works w) ?_
    have hh := h n.fn p
    generalize role n.fn p = r, role' n.fn p = r' at hr hh ⊢
    cases hh with
    | same => exact hr
    | closes => exact .inl rfl
    | reads | computes => exact hr.elim nofun nofun
  | given =>
    intro f p w b o ns n op vs c hT hf ht hr
    refine K .given ((told_here h).1 hT) hf ht ?_
    have hh := h f p
    generalize role f p = r, role' f p = r' at hr hh ⊢
    cases hh <;> first | exact hr | exact hr.elim nofun nofun
  | elements =>
    intro x ns n p vs y g' e w' c w hr
    refine K .elements (works w) ?_
    have hh := h n.fn p
    generalize role n.fn p = r, role' n.fn p = r' at hr hh ⊢
    cases hh <;> first | exact hr | exact hr.elim nofun (·.elim nofun nofun)
  | ended => exact fun hT => K .ended ((told_here h).1 hT)
  | alone => exact fun w => K .alone (works w)
  | called => exact K .called
  | order => exact K .order
  | asks => exact fun w => K .asks (works w)
  | rest => exact fun w => K .rest (works w)
  | meets => exact K .meets

end

end ReactCompiler.Rules

namespace ReactCompiler.Blocks

open Tree Rules

variable {M : Meaning}

theorem roleHere_here (role : M.Fn → Action M.Op → Role) (G : M.Fn → Guide M.Op M.Ask) (f : M.Fn) (p : At M) :
    (roleAt role f p).Here (roleAt (fun f => roleHere (role f) (G f)) f p) := by
  unfold roleAt
  split
  · next a _ _ =>
    show (role f a).Here (roleHere (role f) (G f) a)
    cases a with
    | op o args k targets =>
      unfold roleHere
      simp only
      generalize role f (.op o args k targets) = r
      by_cases he : (reaches (G f) args).isEmpty = true
      · rw [ite_eq_left he]; exact .same
      · rw [ite_eq_right he]; cases r <;> first | exact .same | exact .closes | exact .reads | exact .computes
    | _ => exact .same
  · exact .same

end ReactCompiler.Blocks
