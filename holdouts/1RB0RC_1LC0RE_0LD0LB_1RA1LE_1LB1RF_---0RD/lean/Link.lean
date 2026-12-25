import Machine
import M158007

/-!
# The link between the two token counters

`T` = 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD (`H145349`) and `U` = 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA
(`H158007`) share a table (`ren`): U is T's table started in state D (`haltsU_iff`).

From step 177 of T and step 160 of U the two tapes are equal up to their right ends, where T has `1 1` and U has
nothing.  `JC` is the common part: a configuration of `J` stands for one of T (`cfgT`: the common right part, then `1 1`,
then blank) and one of U (`cfgU`: the common right part, then blank).  `J` runs T's table on the common part.  When
the head leaves it on the right there is one rule, `endrule`: in state D with `1 1 0 1 0` on the left, T makes 27
steps and U 17, and both are again a common part, 3 cells longer, with T's extra `1 1` behind it.  Any other arrival is *bad*: `J` stops.

* `halts_iff_of_never_bad`: if no arrival is bad, T halts if and only if U halts.
* `linked_or_bad`: with no assumption, either that holds or some arrival is bad.

A bad arrival is possible for other left words (see the README), so the hypothesis cannot be dropped by a local
argument.  `Jump.lean` proves that none occurs for a very long time.
-/

namespace H145349.Link

open TM

/-! ## U is T's table started in D -/

/-- U's states in T's names. -/
def ren : H158007.St → St
  | .A => .D | .B => .A | .C => .B | .D => .C | .E => .E | .F => .F

/-- And back. -/
def unren : St → H158007.St
  | .D => .A | .A => .B | .B => .C | .C => .D | .E => .E | .F => .F

theorem unren_ren (s : H158007.St) : unren (ren s) = s := by cases s <;> rfl

def renC (c : H158007.Config) : Config := ⟨c.l, c.r, ren c.st⟩

theorem ren_step (c : H158007.Config) : step (renC c) = (H158007.step c).map renC := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, H158007.step, TM.step, renC, ren, trans, H158007.trans, h]

theorem ren_steps (n : Nat) (c : H158007.Config) : steps n (renC c) = (H158007.steps n c).map renC := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, H158007.steps, TM.steps]
    have h := ren_step c
    simp only [step, H158007.step] at h
    rw [h]
    cases TM.step H158007.trans c with
    | none => rfl
    | some d => exact ih d

/-- The start of U, in T's table. -/
abbrev initU : Config := TM.blankCfg .D

theorem haltsU_iff : H158007.HaltsFromBlank ↔ Halts trans initU := by
  have e : initU = renC H158007.init := rfl
  constructor
  · rintro ⟨n, c, h1, h2⟩
    refine ⟨n, renC c, ?_, ?_⟩
    · rw [e]; have := ren_steps n H158007.init; simp only [steps, H158007.steps] at this; rw [this, h1]; rfl
    · have := ren_step c; simp only [step, H158007.step] at this; rw [this, h2]; rfl
  · rintro ⟨n, c, h1, h2⟩
    have h := ren_steps n H158007.init
    simp only [steps, H158007.steps] at h
    rw [e, h] at h1
    cases hd : TM.steps H158007.trans n H158007.init with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      subst h1
      refine ⟨n, d, hd, ?_⟩
      have h3 := ren_step d
      simp only [step, H158007.step] at h3
      rw [h2] at h3
      cases hs : TM.step H158007.trans d with
      | none => rfl
      | some x => rw [hs] at h3; cases h3

/-! ## The joint run -/

/-- The common part: the left word (nearest first, blank behind it), the common right part, the state. -/
structure JC where
  l : List Bool
  r : List Bool
  st : St
  deriving DecidableEq

/-- What stands behind the common right part: `1 1` for T, nothing for U. -/
def xT : Tape := cons true (cons true blank)

def cfg (X : Tape) (c : JC) : Config := ⟨app c.l blank, app c.r X, c.st⟩
abbrev cfgT := cfg xT
abbrev cfgU := cfg blank

/-- One step of the joint run: a step of the table, or the end rule. -/
def jstep (c : JC) : Option JC :=
  match c.r with
  | [] =>
    match c.st, c.l with
    | .D, false :: true :: false :: true :: true :: l =>
      some ⟨false :: true :: false :: true :: l, [true, true, false, true], .C⟩
    | _, _ => none
  | a :: r =>
    match trans c.st a with
    | none => none
    | some (w, .R, s) => some ⟨w :: c.l, r, s⟩
    | some (w, .L, s) => some ⟨c.l.tail, c.l.headD false :: w :: r, s⟩

def jsteps : Nat → JC → Option JC
  | 0, c => some c
  | n + 1, c =>
    match jstep c with
    | none => none
    | some d => jsteps n d

/-- The head has left the common part in a way the end rule does not cover. -/
def Bad (c : JC) : Prop := c.r = [] ∧ jstep c = none

theorem app_left (l : List Bool) :
    (app l blank) 0 = l.headD false ∧ tail (app l blank) = app l.tail blank := ⟨app_head l, app_tail l⟩

/-- Inside the common part a step of J is a step of the table, whatever stands behind. -/
theorem jstep_table (X : Tape) {c d : JC} (hr : c.r ≠ []) (h : jstep c = some d) :
    step (cfg X c) = some (cfg X d) := by
  obtain ⟨l, r, s⟩ := c
  cases r with
  | nil => exact absurd rfl hr
  | cons a r =>
    simp only [jstep] at h
    simp only [step, TM.step, cfg, app_cons, cons_zero, tail_cons]
    cases ht : trans s a with
    | none => rw [ht] at h; cases h
    | some t =>
      obtain ⟨w, m, q⟩ := t
      rw [ht] at h
      cases m <;> simp only [Option.some.injEq] at h <;> subst h
      · simp only [app_cons, app_head, app_tail]
      · rfl

/-- Inside the common part J stops only where the table halts. -/
theorem jstep_none (X : Tape) {c : JC} (hr : c.r ≠ []) (h : jstep c = none) : step (cfg X c) = none := by
  obtain ⟨l, r, s⟩ := c
  cases r with
  | nil => exact absurd rfl hr
  | cons a r =>
    simp only [jstep] at h
    simp only [step, TM.step, cfg, app_cons, cons_zero]
    cases ht : trans s a with
    | none => rfl
    | some t =>
      obtain ⟨w, m, q⟩ := t
      rw [ht] at h
      cases m <;> cases h

/-- The end rule for T. -/
theorem endT (L : Tape) :
    steps 27 ⟨app [false, true, false, true, true] L, xT, .D⟩ =
      some ⟨app [false, true, false, true] L, app [true, true, false, true] xT, .C⟩ := rfl

/-- The end rule for U. -/
theorem endU (L : Tape) :
    steps 17 ⟨app [false, true, false, true, true] L, blank, .D⟩ =
      some ⟨app [false, true, false, true] L, app [true, true, false, true] blank, .C⟩ := rfl

theorem jstep_end {l : List Bool} {s : St} {d : JC} (h : jstep ⟨l, [], s⟩ = some d) :
    steps 27 (cfgT ⟨l, [], s⟩) = some (cfgT d) ∧ steps 17 (cfgU ⟨l, [], s⟩) = some (cfgU d) := by
  simp only [jstep] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨endT _, endU _⟩
  · cases h

/-- Every step of J is at least one step of T and at least one of U. -/
theorem jstep_sound {c d : JC} (h : jstep c = some d) :
    (∃ a, 1 ≤ a ∧ steps a (cfgT c) = some (cfgT d)) ∧ (∃ b, 1 ≤ b ∧ steps b (cfgU c) = some (cfgU d)) := by
  by_cases hr : c.r = []
  · obtain ⟨l, r, s⟩ := c
    simp only at hr
    subst hr
    exact ⟨⟨27, by omega, (jstep_end h).1⟩, ⟨17, by omega, (jstep_end h).2⟩⟩
  · have one : ∀ X, steps 1 (cfg X c) = some (cfg X d) := by
      intro X
      have := jstep_table X hr h
      simp only [step] at this
      simp only [steps, TM.steps, this]
    exact ⟨⟨1, by omega, one _⟩, ⟨1, by omega, one _⟩⟩

theorem jsteps_sound : ∀ (n : Nat) {c d : JC}, jsteps n c = some d →
    (∃ a, n ≤ a ∧ steps a (cfgT c) = some (cfgT d)) ∧ (∃ b, n ≤ b ∧ steps b (cfgU c) = some (cfgU d))
  | 0, c, d, h => by
    simp only [jsteps, Option.some.injEq] at h
    subst h
    exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩⟩
  | n + 1, c, d, h => by
    simp only [jsteps] at h
    cases hs : jstep c with
    | none => rw [hs] at h; cases h
    | some e =>
      rw [hs] at h
      obtain ⟨⟨a, ha, hT⟩, ⟨b, hb, hU⟩⟩ := jstep_sound hs
      obtain ⟨⟨a', ha', hT'⟩, ⟨b', hb', hU'⟩⟩ := jsteps_sound n h
      exact ⟨⟨a + a', by omega, steps_seq trans hT hT'⟩, ⟨b + b', by omega, steps_seq trans hU hU'⟩⟩

/-! ## The start -/

/-- The common part when T first reaches the end (T's step 177, U's step 160). -/
def j0 : JC :=
  ⟨[false, true, false, true, true, true, false, true, false, false, false, true, true, true, true], [], .D⟩

theorem startT : steps 177 init = some (cfgT j0) := by
  have h : fsteps 177 (FCfg.blank .A) = some ⟨j0.l, [true, true], .D⟩ := by decide +kernel
  exact blank_reaches trans h

theorem startU : steps 160 initU = some (cfgU j0) := by
  have h : fsteps 160 (FCfg.blank .D) = some ⟨j0.l, [], .D⟩ := by decide +kernel
  exact blank_reaches trans h

/-! ## The link -/

/-- J's run from `j0` meets an arrival at the end that the end rule does not cover. -/
def EverBad : Prop := ∃ n c, jsteps n j0 = some c ∧ Bad c

theorem jsteps_succ : ∀ (n : Nat) {c d : JC}, jsteps n c = some d → jsteps (n + 1) c = jstep d
  | 0, c, d, h => by
    simp only [jsteps, Option.some.injEq] at h
    subst h
    simp only [jsteps]
    cases jstep c <;> rfl
  | n + 1, c, d, h => by
    simp only [jsteps] at h
    rw [jsteps]
    cases hs : jstep c with
    | none => rw [hs] at h; cases h
    | some e => rw [hs] at h; exact jsteps_succ n h

/-- If J runs forever, so do T and U; if it stops where the table halts, both halt. -/
theorem halts_iff_of_never_bad (hb : ¬ EverBad) : H145349.HaltsFromBlank ↔ H158007.HaltsFromBlank := by
  rw [haltsU_iff]
  by_cases hs : ∃ n c, jsteps n j0 = some c ∧ jstep c = none
  · obtain ⟨n, c, hn, hc⟩ := hs
    have hr : c.r ≠ [] := fun hr => hb ⟨n, c, hn, hr, hc⟩
    obtain ⟨⟨a, _, hT⟩, ⟨b, _, hU⟩⟩ := jsteps_sound n hn
    exact ⟨fun _ => ⟨160 + b, _, steps_seq trans startU hU, jstep_none _ hr hc⟩,
      fun _ => ⟨177 + a, _, steps_seq trans startT hT, jstep_none _ hr hc⟩⟩
  · have def' : ∀ n, ∃ c, jsteps n j0 = some c := by
      intro n
      induction n with
      | zero => exact ⟨j0, rfl⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        cases hd : jstep c with
        | none => exact absurd ⟨n, c, hc, hd⟩ hs
        | some d => exact ⟨d, by rw [jsteps_succ n hc, hd]⟩
    have nT : ¬ Halts trans init := by
      apply not_halts_of_forall
      apply forall_of_unbounded trans (fun m => ∃ c, steps m init = some c) _ (fun m h => h)
      intro n
      obtain ⟨c, hc⟩ := def' n
      obtain ⟨⟨a, ha, hT⟩, _⟩ := jsteps_sound n hc
      exact ⟨177 + a, by omega, _, steps_seq trans startT hT⟩
    have nU : ¬ Halts trans initU := by
      apply not_halts_of_forall
      apply forall_of_unbounded trans (fun m => ∃ c, steps m initU = some c) _ (fun m h => h)
      intro n
      obtain ⟨c, hc⟩ := def' n
      obtain ⟨_, ⟨b, hb', hU⟩⟩ := jsteps_sound n hc
      exact ⟨160 + b, by omega, _, steps_seq trans startU hU⟩
    exact ⟨fun h => absurd h nT, fun h => absurd h nU⟩

/-- With no assumption: the two halt together, or some arrival at the end is bad. -/
theorem linked_or_bad : (H145349.HaltsFromBlank ↔ H158007.HaltsFromBlank) ∨ EverBad :=
  Classical.byCases (fun h : EverBad => Or.inr h) (fun h => Or.inl (halts_iff_of_never_bad h))

end H145349.Link
