import ReactCompiler.Flow.Either

/-!
# What `useMemo` and `useCallback` are when React has forgotten

`useMemo(f, deps)` gives the value of `f()` from this render, or from an earlier one with the same dependencies. React can throw away what it has. It does so only for "a specific reason", and names
some, but says that this "should be fine if you rely on `useMemo` solely as a performance optimization" (https://react.dev/reference/react/useMemo#caveats). So a program that calls it has to be fine
with `f()` in its place.

`forgetting` are the runs of a program in which that happens at any call, and `Forget.covers` says that the program with `f()` there does nothing else. So two things are apart here:

- **What is taken for granted** is the definition of `forgetting`: where `what` says so, another instruction runs in the place of this one. Which ones these are in JavaScript, and why, is said in
  `ReactCompiler.Code.Forget`.
- **What the pass does** is proved: nothing beyond that.
-/

namespace ReactCompiler

/-- What an instruction is when React has forgotten. -/
inductive Forgotten (Op : Type) where
  /-- Another instruction, with some of its operands: `f()` for `useMemo(f, deps)`. -/
  | runs (op : Op) (args : List Place)
  /-- One of its operands: `f` for `useCallback(f, deps)`. -/
  | gives (x : Place)
deriving DecidableEq, Repr

namespace Graph

/-- The instruction that is there then. -/
def Instr.forget {Op : Type} (what : Instr Op → Option (Forgotten Op)) (i : Instr Op) : Instr Op := match what i with
  | none => i
  | some (.runs op args) => { i with action := .op op args .reassign i.action.targets }
  | some (.gives x) => { i with action := .load x }

def Block.forget {Op Ask : Type} (what : Instr Op → Option (Forgotten Op)) (b : Block Op Ask) : Block Op Ask := { b with instrs := b.instrs.map (Instr.forget what) }

/-- A function in which React remembers nothing for the instructions of `what`. -/
def Function.forget {Op Ask : Type} (what : Instr Op → Option (Forgotten Op)) (f : Function Op Ask) : Function Op Ask := { f with blocks := f.blocks.map (Block.forget what) }

theorem Function.forget_none {Op Ask : Type} (f : Function Op Ask) : f.forget (fun _ => none) = f := by
  have h : Block.forget (Op := Op) (Ask := Ask) (fun _ => none) = id := funext fun b => congrArg (fun is => { b with instrs := is }) (List.map_id b.instrs)
  exact congrArg (fun bs => { f with blocks := bs }) ((congrArg (List.map · f.blocks) h).trans (List.map_id f.blocks))

/-- The new instruction has no other operands than the old one. -/
def Fair {Op : Type} (what : Instr Op → Option (Forgotten Op)) : Prop := ∀ i k, what i = some k → match k with
  | .runs _ xs => ∃ op args kind targets, i.action = .op op args kind targets ∧ ∀ x ∈ xs, x ∈ args
  | .gives _ => i.action.targets = []

variable {M : Meaning} (what : M.Fn → Instr M.Op → Option (Forgotten M.Op))

/-- React has forgotten what it had for the instruction that comes next. -/
inductive Forgets : Conf (form M) → Conf (form M) → Prop where
  | runs {f b i rest last vars w below op args vs} (h : what f i = some (.runs op args)) (hv : vars.read (args.map Place.id) = some vs) :
      Forgets ⟨.function f (.block b (i :: rest) last vars) w, below⟩ ⟨.instr (M.start op vs w), .function f (.block b (i :: rest) last vars) :: below⟩
  | gives {f b i rest last vars w below x} (h : what f i = some (.gives x)) :
      Forgets ⟨.function f (.block b (i :: rest) last vars) w, below⟩ ⟨.function f (.block b rest last (vars.set i.lvalue.id (vars x.id))) w, below⟩

/-- spec 001 FR2: the runs of a program in which objects may be reused, and in which React can forget at any time what it has for the instructions of `what`. -/
def forgetting (mem : Memory M) (P : Program (form M)) : Runs M where
  State := Conf (form M) × Past mem
  start := (reusing mem P).start
  next c c' := (reusing mem P).next c c' ∨ ∃ d, Past.Reuses c d ∧ Forgets what d.1 c'.1 ∧ d.2.Leaves d.1 c'.1 ∧ c'.2 = d.2
  waits := (reusing mem P).waits
  gets := (reusing mem P).gets
  ends := (reusing mem P).ends
  stops := (reusing mem P).stops

namespace Forget

/-! ## Places of both programs that belong together -/

def at_ (what : Instr M.Op → Option (Forgotten M.Op)) : At M → At M
  | .block b rest last vars => .block b (rest.map (Instr.forget what)) last vars
  | p => p

def layer : Layer (form M) → Layer (form M)
  | .function f p => .function f (at_ (what f) p)
  | .instr g => .instr g

def conf (c : Conf (form M)) : Conf (form M) := ⟨match c.now with
  | .function f p w => .function f (at_ (what f) p) w
  | .instr g => .instr g, c.below.map (layer what)⟩

/-- The program in which React remembers nothing. -/
abbrev program (P : Program (form M)) : Program (form M) := fun f => (P f).forget (what f)

section
variable {h : Instr M.Op → Option (Forgotten M.Op)} (f : Function M.Op M.Ask)

theorem block?_eq (id : Nat) : (f.forget h).block? id = (f.block? id).map (Block.forget h) := by
  simp only [Function.block?, Function.forget, List.find?_map]; rfl

theorem jump_eq (s t : Nat) (vars : Vars M) : (f.forget h).jump s t vars = at_ h (f.jump s t vars) := by
  simp only [Function.jump, block?_eq]
  cases f.block? t <;> rfl

theorem enter_eq (vs : List M.Value) : (f.forget h).enter vs = at_ h (f.enter vs) := jump_eq f _ _ _

theorem leave_eq (b : Nat) (vars : Vars M) (e : Exit M.Ask) : (f.forget h).leave b vars e = (f.leave b vars e).map (at_ h) := by
  cases e <;> simp only [Function.leave, jump_eq] <;> (try split) <;> rfl

/-- Where both go on when an instruction has ended. -/
theorem after_eq (hf : Fair h) (p : At M) (e : End M.Value) : (f.forget h).after (at_ h p) e = at_ h (f.after p e) := by
  cases p with
  | ends | stops => rfl
  | block b rest last vars => cases rest with
    | nil => rfl
    | cons i rest =>
      have targets : (i.forget h).action.targets = i.action.targets := by
        unfold Instr.forget
        cases hi : h i with
        | none => rfl
        | some k => cases k with
          | runs => rfl
          | gives => exact (hf i _ hi).symm
      have lvalue : (i.forget h).lvalue = i.lvalue := by unfold Instr.forget; split <;> rfl
      cases e with
      | value v => simp only [at_, List.map_cons, Function.after, targets, lvalue]
      | thrown v =>
        simp only [at_, List.map_cons, Function.after]
        cases last.handler with
        | none => rfl
        | some g => simp only [jump_eq]; rfl

theorem map_eq (k : M.Value → M.Value) (p : At M) : (at_ h p).map k = at_ h (p.map k) := by cases p <;> rfl

theorem read_none {vars : Vars M} {xs args : List Place} (hx : ∀ x ∈ xs, x ∈ args) (hr : vars.read (xs.map Place.id) = none) : vars.read (args.map Place.id) = none := by
  have some_of {ys : List Place} {vs} (hs : vars.read (ys.map Place.id) = some vs) : ∀ y ∈ ys, ∃ v, vars y.id = some v := by
    induction ys generalizing vs with
    | nil => nofun
    | cons y ys ih =>
      simp only [List.map_cons, Vars.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨v, hv, _, hs, _⟩ := hs
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨v, hv⟩
      · exact ih hs z hz
  have all {ys : List Place} (hs : ∀ y ∈ ys, ∃ v, vars y.id = some v) : ∃ vs, vars.read (ys.map Place.id) = some vs := by
    induction ys with
    | nil => exact ⟨[], rfl⟩
    | cons y ys ih =>
      obtain ⟨v, hv⟩ := hs y List.mem_cons_self
      obtain ⟨vs, hvs⟩ := ih fun z hz => hs z (List.mem_cons_of_mem _ hz)
      exact ⟨v :: vs, by simp only [List.map_cons, Vars.read, hv, hvs, Option.bind_some, Option.map_some]⟩
  cases ha : vars.read (args.map Place.id) with
  | none => rfl
  | some vs =>
    obtain ⟨ws, hw⟩ := all fun x hxs => some_of ha x (hx x hxs)
    rw [hw] at hr; cases hr

end

section
variable {what} {P : Program (form M)} {mem : Memory M}

theorem back_eq (hf : ∀ f, Fair (what f)) (e : End M.Value) (w : M.World) (below : List (Layer (form M))) :
    goesBack (program what P) e w (below.map (layer what)) = match goesBack P e w below with
      | .next c => .next (conf what c)
      | .ended e w => .ended e w
      | .needs g _ => .needs g fun _ => none
      | .stopped => .stopped := by
  cases below with
  | nil => rfl
  | cons l below => cases l with
    | instr g => rfl
    | function f p =>
      have := after_eq (P f) (hf f) p e
      simp only [List.map_cons, layer, goesBack, conf]
      exact congrArg (fun p => Stage.next ⟨.function f p w, _⟩) this

/-- What the second program does next, the first one does too, or React forgets there. -/
inductive Meets (c : Conf (form M)) : Stage (form M) → Prop where
  | next {c'} (h : step P c = .next c') : Meets c (.next (conf what c'))
  | forgets {c'} (h : Forgets what c c') (hi : ∃ f p w, c.now = .function f p w) : Meets c (.next (conf what c'))
  | needs {g k} (h : step P c = .needs g k) : Meets c (.needs g fun x => (k x).map (conf what))
  | ended {e w} (h : step P c = .ended e w) : Meets c (.ended e w)
  | stopped {s} (h : step P c = .stopped) : Meets c s

theorem meets (hf : ∀ f, Fair (what f)) (c : Conf (form M)) : Meets (what := what) (P := P) c (step (program what P) (conf what c)) := by
  have back {e w below} (h : step P c = goesBack P e w below) : Meets (what := what) (P := P) c (goesBack (program what P) e w (below.map (layer what))) := by
    rw [back_eq hf]
    cases hb : goesBack P e w below with
    | next => exact .next (h.trans hb)
    | ended => exact .ended (h.trans hb)
    | needs => unfold goesBack at hb; split at hb <;> cases hb
    | stopped => exact .stopped (h.trans hb)
  obtain ⟨now, below⟩ := c
  cases now with
  | instr g =>
    simp only [conf, step] at back ⊢
    cases hs : M.step g with
    | next g' => exact .next (c' := ⟨.instr g', below⟩) (by simp only [step, hs])
    | needs k =>
      have := Meets.needs (what := what) (P := P) (c := ⟨.instr g, below⟩) (g := g) (k := fun x => (k x).map fun g' => ⟨.instr g', below⟩) (by simp only [step, hs])
      simpa only [Option.map_map, Function.comp_def, conf] using this
    | calls f args w =>
      have e : (form M).enter (program what P f) args = at_ (what f) ((P f).enter args) := enter_eq (P f) args
      have := Meets.next (what := what) (P := P) (c := ⟨.instr g, below⟩) (c' := ⟨.function f ((form M).enter (P f) args) w, .instr g :: below⟩) (by simp only [step, hs])
      exact (congrArg (fun p => Meets (what := what) (P := P) ⟨.instr g, below⟩ (.next ⟨.function f p w, .instr g :: below.map (layer what)⟩)) e).mpr this
    | ends e w => exact back (by simp only [hs])
    | stops => exact .stopped (by simp only [step, hs])
  | function f p w =>
    have same {t : Turn M (At M)} (ht : (P f).turn p = t) (ht' : ((P f).forget (what f)).turn (at_ (what f) p) = t.map (at_ (what f))) :
        Meets (what := what) (P := P) ⟨.function f p w, below⟩ (step (program what P) (conf what ⟨.function f p w, below⟩)) := by
      have ht₁ : (form M).turn (P f) p = t := ht
      simp only [conf, step, form, program, ht'] at back ⊢
      cases t with
      | goes p' => exact .next (c' := ⟨.function f p' w, below⟩) (by simp only [step, ht₁])
      | runs op vs => exact .next (c' := ⟨.instr (M.start op vs w), .function f p :: below⟩) (by simp only [step, ht₁])
      | ends e => exact back (by simp only [ht])
      | stops => exact .stopped (by simp only [step, ht₁])
    cases p with
    | ends e => exact same (t := .ends e) rfl rfl
    | stops => exact same (t := .stops) rfl rfl
    | block b rest last vars => cases rest with
      | nil => exact same rfl (leave_eq (P f) b vars last.exit)
      | cons i rest =>
        cases hi : what f i with
        | none =>
          refine same rfl ?_
          have : i.forget (what f) = i := by simp only [Instr.forget, hi]
          simp only [at_, List.map_cons, this, Function.turn]
          cases i.action.act Place.id vars <;> rfl
        | some k => cases k with
          | gives x =>
            have := Meets.forgets (what := what) (P := P) (.gives (b := b) (rest := rest) (last := last) (vars := vars) (w := w) (below := below) hi) ⟨_, _, _, rfl⟩
            simpa only [conf, step, form, program, at_, List.map_cons, Instr.forget, hi, Function.turn, Action.act] using this
          | runs op args =>
            cases hv : vars.read (args.map Place.id) with
            | some vs =>
              have := Meets.forgets (what := what) (P := P) (.runs (b := b) (rest := rest) (last := last) (w := w) (below := below) hi hv) ⟨_, _, _, rfl⟩
              have hs : step (program what P) (conf what ⟨.function f (.block b (i :: rest) last vars) w, below⟩) =
                  .next (conf what ⟨.instr (M.start op vs w), .function f (.block b (i :: rest) last vars) :: below⟩) := by
                have : (form M).turn (program what P f) (at_ (what f) (.block b (i :: rest) last vars)) = .runs op vs := by
                  simp only [form, at_, List.map_cons, Instr.forget, hi, Function.turn, Action.act, hv]
                simp only [step, conf, this]; rfl
              rw [hs]; exact this
            | none =>
              obtain ⟨op', args', kind, targets, ha, hx⟩ := hf f i _ hi
              exact .stopped (by simp only [step, form, Function.turn, ha, Action.act, read_none hx hv])

theorem world_eq (c : Conf (form M)) : (conf what c).world mem = c.world mem := by obtain ⟨now, _⟩ := c; cases now <;> rfl

theorem on_eq (s : mem.Ref → mem.Ref) (below : List (Layer (form M))) : (below.map (layer what)).map (·.on mem s) = (below.map (·.on mem s)).map (layer what) := by
  simp only [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  cases l with
  | instr => rfl
  | function f p => exact congrArg (Layer.function f) (map_eq _ p)

/-- The first one reuses the same objects. -/
theorem reuses {c : Conf (form M)} {o : Past mem} {d : Conf (form M) × Past mem} (h : Past.Reuses (conf what c, o) d) : ∃ d₁, Past.Reuses (c, o) (d₁, d.2) ∧ d.1 = conf what d₁ := by
  generalize hc : (conf what c, o) = x at h
  induction h generalizing c o with
  | nothing => cases hc; exact ⟨c, .nothing, rfl⟩
  | @objects f p w w' below o' call calls s d hcalls hr _ ih =>
    obtain ⟨now, below₁⟩ := c
    cases now with
    | instr => cases hc
    | function f₁ p₁ w₁ =>
      cases hc
      obtain ⟨d₁, hd, he⟩ := ih (c := ⟨.function f ((form M).map (mem.onValue s) p₁) w', below₁.map (·.on mem s)⟩) (o := o'.with s call calls) (by
        simp only [conf, on_eq]
        exact congrArg (fun p => ((⟨.function f p w', _⟩ : Conf (form M)), _)) (map_eq _ p₁).symm)
      exact ⟨d₁, .objects hcalls hr hd, he⟩

theorem after_past (c : Conf (form M)) (o : Past mem) : o.after (program what P) (conf what c) = o.after P c := by
  obtain ⟨now, below⟩ := c
  cases now with
  | instr g => rfl
  | function f p w =>
    -- what ends in the one ends in the other
    have ends : ∀ e, (P f).turn p = .ends e ↔ ((P f).forget (what f)).turn (at_ (what f) p) = .ends e := by
      intro e
      cases p with
      | ends | stops => exact Iff.rfl
      | block b rest last vars => cases rest with
        | nil =>
          have := leave_eq (h := what f) (P f) b vars last.exit
          simp only [at_, List.map_nil, Function.turn, this]
          cases Function.leave (P f) b vars last.exit <;> simp [Turn.map]
        | cons i rest =>
          have no (j : Instr M.Op) (js) : (Function.turn (P f) (.block b (j :: js) last vars) : Turn M (At M)) ≠ .ends e := by
            simp only [Function.turn]; cases j.action.act Place.id vars <;> nofun
          exact ⟨fun h => absurd h (no _ _), fun h => absurd h (no _ _)⟩
    simp only [conf, Past.after, form, program]
    cases ho : o.calls with
    | nil => cases h₁ : (P f).turn p <;> cases h₂ : ((P f).forget (what f)).turn (at_ (what f) p) <;> rfl
    | cons call calls =>
      cases h₁ : (P f).turn p with
      | ends e => rw [(ends e).1 h₁]
      | _ => cases h₂ : ((P f).forget (what f)).turn (at_ (what f) p) with
        | ends e => rw [(ends e).2 h₂] at h₁; cases h₁
        | _ => rfl

/-- spec 002 FR1: whatever a program does in which React remembers nothing for some instructions, it can do when React may forget at any time what it has for them. -/
theorem covers (hf : ∀ f, Fair (what f)) (P : Program (form M)) (g : M.Going) : Covers (.equal M) g (forgetting what mem P) (reusing mem (program what P)) := by
  have stops {c d : Conf (form M)} {o o' : Past mem} (hr : Past.Reuses (c, o) (d, o')) (hs : step P d = .stopped) : (forgetting what mem P).MayStop (c, o) := ⟨_, .here, _, hr, hs⟩
  refine .of_states (A := forgetting what mem P) (B := reusing mem (program what P)) (At := fun a b => b = (conf what a.1, a.2)) (fun _ => 0) rfl ?_ ?_ ?_ ?_
  · rintro ⟨c, o⟩ _ ⟨c', o'⟩ rfl ⟨⟨d, o₁⟩, hr, hs, hl, ho⟩
    obtain ⟨d, hr, rfl⟩ := reuses hr
    have hm := meets hf (P := P) d
    have hs : step (program what P) (conf what d) = .next c' := hs
    rw [hs] at hm
    generalize hx : Stage.next c' = x at hm
    cases hm with
    | @next c₁ h =>
      cases hx
      refine .inl ⟨(c₁, o'), ⟨(c₁, o'), .inl ⟨(d, o₁), hr, h, fun r hk => ?_, ho.trans (after_past d o₁)⟩, .here⟩, rfl⟩
      have := hl r hk; rwa [world_eq, world_eq] at this
    | @forgets c₁ h hi =>
      cases hx
      refine .inl ⟨(c₁, o'), ⟨(c₁, o'), .inr ⟨(d, o₁), hr, h, fun r hk => ?_, ?_⟩, .here⟩, rfl⟩
      · have := hl r hk; rwa [world_eq, world_eq] at this
      · refine ho.trans ?_
        obtain ⟨f, p, w, hi⟩ := hi
        obtain ⟨now, below⟩ := d
        cases hi
        refine after_function (P := program what P) fun e he => ?_
        have he : ((P f).forget (what f)).turn (at_ (what f) p) = .ends e := he
        cases h with
        | runs | gives =>
          simp only [at_, List.map_cons, Function.turn] at he
          split at he <;> cases he
    | needs | ended => cases hx
    | stopped h => exact .inr (.inr (stops hr h))
  · rintro ⟨c, o⟩ _ s rfl hs
    cases hs with
    | waits hw =>
      obtain ⟨k, hk⟩ := hw
      have hm := meets hf (P := P) c
      have hk : step (program what P) (conf what c) = .needs _ k := hk
      rw [hk] at hm
      generalize hx : Stage.needs _ k = x at hm
      cases hm with
      | needs h => cases hx; exact .inl ⟨_, (), _, .here, .waits ⟨_, h⟩, .waits rfl⟩
      | stopped h => exact .inr (stops .nothing h)
      | _ => cases hx
    | @ended e w he =>
      obtain ⟨⟨d, o₁⟩, hr, hs⟩ := he
      obtain ⟨d, hr, rfl⟩ := reuses hr
      have hm := meets hf (P := P) d
      have hs : step (program what P) (conf what d) = .ended e w := hs
      rw [hs] at hm
      generalize hx : Stage.ended e w = x at hm
      cases hm with
      | ended h => cases hx; exact .inl ⟨_, (), _, .here, .ended ⟨_, hr, h⟩, .ended (.refl (fun _ => rfl) _) rfl⟩
      | stopped h => exact .inr (stops hr h)
      | _ => cases hx
  · rintro ⟨c, o⟩ _ g x ⟨c', o'⟩ rfl ⟨k, hk⟩ ⟨g', k', hk', hx', hl, ho⟩
    have hm := meets hf (P := P) c
    have hk : step (program what P) (conf what c) = .needs g k := hk
    have hk' : step (program what P) (conf what c) = .needs g' k' := hk'
    rw [hk] at hk'; cases hk'
    rw [hk] at hm
    generalize hy : Stage.needs g k = y at hm
    cases hm with
    | @needs g l h =>
      cases hy
      obtain ⟨c₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hx'
      refine .inl ⟨(c, o), _, (), (c₁, o'), .here, ⟨_, h⟩, rfl, ⟨_, _, h, h₁, fun r hr => ?_, ho⟩, rfl⟩
      have := hl r hr; rwa [world_eq, world_eq] at this
    | stopped h => exact .inr (stops .nothing h)
    | _ => cases hy
  · rintro ⟨c, o⟩ _ rfl ⟨⟨d, o₁⟩, hr, hs⟩
    obtain ⟨d, hr, rfl⟩ := reuses hr
    have hm := meets hf (P := P) d
    have hs : step (program what P) (conf what d) = .stopped := hs
    rw [hs] at hm
    generalize hx : (Stage.stopped : Stage (form M)) = x at hm
    cases hm with
    | stopped h => exact stops hr h
    | _ => cases hx

/-- In a program without such instructions there is nothing to forget. -/
theorem nothing (P : Program (form M)) : forgetting (fun _ _ => none) mem P = reusing mem P := by
  have : (forgetting (fun _ _ => none) mem P).next = (reusing mem P).next := by
    funext c c'
    refine propext ⟨fun h => h.elim id ?_, .inl⟩
    rintro ⟨⟨d, _⟩, _, hf, _⟩
    generalize c'.1 = e at hf
    cases hf with | runs h | gives h => cases h
  exact congrArg (fun n => ({ reusing mem P with next := n } : Runs M)) this

end

end Forget

end Graph

end ReactCompiler
