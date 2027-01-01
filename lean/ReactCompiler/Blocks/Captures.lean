import ReactCompiler.Blocks.Layers

/-!
# A function that captures something

A function that captures an object of this render has it in it, as `{ a }` has. The check takes it for such an object then (`capturing`). The rules say less of these than of functions, so a
program that keeps them keeps them that way, too (`Kept.captures`).
-/

namespace ReactCompiler.Rules

section
variable {M : Meaning} {F : Form M} {mem : Memory M} {P : Program F} {role role' : M.Fn → F.Place → Role}
  (h : ∀ f p, role' f p = role f p ∨ role f p = .closes ∧ role' f p = .captures)
include h

theorem told_captures {g : M.Going} {x : State (F := F) mem} {ns : List (Note mem F)} : Told P role' g x ns ↔ Told P role g x ns := by
  have done_ (n : Note mem F) (x : State (F := F) mem) : n.done role' x = n.done role x := by
    unfold Note.done
    split
    · rfl
    · next p vs y _ => rcases h n.fn p with e | ⟨e, e'⟩ <;> simp only [e, *]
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

/-- A program keeps the rules, too, when a function that it makes is taken for any other object. -/
theorem Kept.captures {A : Footing mem} {render : M.Fn → Bool} {R : React M} {g : M.Going} (K : Kept P role A render R g) : Kept P role' A render R g := by
  have works {x ns n p vs y} (w : Works mem P role' render g x ns n p vs y) : Works mem P role render g x ns n p vs y := by
    refine ⟨(told_captures h).1 w.told, w.note, w.render, w.now, ?_⟩
    have := w.noHook
    rcases h n.fn p with e | ⟨e, _⟩
    · rwa [e] at this
    · rw [e]; rfl
  intro r
  cases r with
  | looks => exact fun w hn => K .looks (works w) hn
  | quiet =>
    intro x ns n p vs y c w hr hs t ht hne
    rcases h n.fn p with e | ⟨e, e'⟩
    · rw [e] at hr ⊢; exact K .quiet (works w) hr hs t ht hne
    · refine (K .quiet (works w) (by rw [e]; exact nofun) hs t ht hne).imp_right fun h => ?_
      rw [e] at h; cases h.1
  | reads =>
    intro x ns n p vs y g' v w' w hr
    refine K .reads (works w) ?_
    rcases h n.fn p with e | ⟨_, e⟩
    · rwa [e] at hr
    · rw [e] at hr; cases hr
  | computes =>
    intro x ns n p vs y g' v w' w hr
    refine K .computes (works w) ?_
    rcases h n.fn p with e | ⟨_, e⟩
    · rwa [e] at hr
    · rw [e] at hr; cases hr
  | makes =>
    intro x ns n p vs y g' v w' w hr
    refine K .makes (works w) ?_
    rcases h n.fn p with e | ⟨e, _⟩
    · rwa [e] at hr
    · exact .inr (.inl e)
  | closes =>
    intro x ns n p vs y g' v w' w hr
    refine K .closes (works w) ?_
    rcases h n.fn p with e | ⟨e, _⟩
    · rwa [e] at hr
    · exact .inl e
  | given =>
    intro f p w b o ns n op vs c hT hf ht hr
    refine K .given ((told_captures h).1 hT) hf ht ?_
    rcases h f p with e | ⟨_, e⟩
    · rwa [e] at hr
    · rw [e] at hr; exact hr.elim nofun nofun
  | elements =>
    intro x ns n p vs y g' e w' c w hr
    refine K .elements (works w) ?_
    rcases h n.fn p with e | ⟨_, e⟩
    · rwa [e] at hr
    · rw [e] at hr; exact hr.elim nofun nofun
  | ended => exact fun hT => K .ended ((told_captures h).1 hT)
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

theorem capturing_captures (role : M.Fn → Action M.Op → Role) (G : M.Fn → Guide M.Op M.Ask) (f : M.Fn) (p : At M) :
    roleAt (fun f => capturing (role f) (G f)) f p = roleAt role f p ∨ roleAt role f p = .closes ∧ roleAt (fun f => capturing (role f) (G f)) f p = .captures := by
  unfold roleAt
  split
  · next a _ _ =>
    show capturing (role f) (G f) a = role f a ∨ role f a = .closes ∧ capturing (role f) (G f) a = .captures
    unfold capturing
    split
    · next args _ _ hr =>
      by_cases h : (reaches (G f) args).isEmpty = true
      · rw [ite_eq_left h]; exact .inl hr.symm
      · rw [ite_eq_right h]; exact .inr ⟨hr, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

end ReactCompiler.Blocks
