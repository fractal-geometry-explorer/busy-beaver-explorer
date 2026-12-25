import Machine
import FarEnd
import XPass

/-!
# Four holdouts, one table, two starts

The table `U89727.trans` of `Union.lean` stops in two places: `E` reading 1 and `G` reading 1.  Each of the four holdouts below
follows it step for step, up to the names of the states (and left and right exchanged for one of them), as long as it does
not stop (`steps_…`).  At a stop exactly one machine of a pair halts, and the other goes on (`stop_…`).

    H89727   1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA   halts at the stop E     start A
    H71717   1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---   halts at the stop G     start A (its step 25 is step 11 of the table)
    H87823   1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC   halts at the stop E     start E
    H149064  1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---   halts at the stop G     start E

So for the pair with start A (`neither_halts_A`) and for the pair with start E (`neither_halts_E`): neither machine
halts exactly when the table never stops.  This does not say that the machines of a pair halt together: if the table
stops, one of them halts there, and what the other does afterwards is not known.
-/

namespace Link

open TM U89727

local notation "run" => TM.steps U89727.trans
local notation "move" => TM.step U89727.trans

inductive S6 where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- 1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB--- -/
def H71717 : S6 → Bool → Option (Bool × Dir × S6)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (false, .L, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (true, .L, .A)
  | .D, true => some (true, .L, .F)
  | .E, false => some (false, .L, .B)
  | .E, true => some (false, .R, .D)
  | .F, false => some (false, .L, .B)
  | .F, true => none

/-- 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC -/
def H87823 : S6 → Bool → Option (Bool × Dir × S6)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (false, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .F)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .F)
  | .E, false => some (true, .R, .B)
  | .E, true => some (false, .L, .D)
  | .F, false => some (false, .R, .E)
  | .F, true => some (false, .L, .C)

/-- 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA--- -/
def H149064 : S6 → Bool → Option (Bool × Dir × S6)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .D)
  | .B, false => some (false, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .F)
  | .D, false => some (true, .L, .A)
  | .D, true => some (false, .L, .E)
  | .E, false => some (false, .R, .A)
  | .E, true => some (false, .L, .C)
  | .F, false => some (false, .R, .A)
  | .F, true => none

/-- The names of the table's states in each machine. -/
def n89727 : St → H89727.St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F | .G => .F
def n71717 : St → S6
  | .A => .D | .B => .A | .C => .B | .D => .C | .E => .B | .F => .E | .G => .F
def n87823 : St → S6
  | .A => .C | .B => .D | .C => .E | .D => .B | .E => .A | .F => .F | .G => .F
def n149064 : St → S6
  | .A => .C | .B => .D | .C => .A | .D => .B | .E => .A | .F => .E | .G => .F

section Follow

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {f : Config → Cfg Q}

theorem steps_of_step (h : ∀ c d, move c = some d → TM.step δ (f c) = some (f d)) :
    ∀ (n : Nat) {c d : Config}, run n c = some d → TM.steps δ n (f c) = some (f d) := by
  intro n
  induction n with
  | zero => intro c d hc; cases hc; rfl
  | succ n ih =>
    intro c d hc
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at hc
    | some e =>
      rw [steps_succ_of_step trans n hs] at hc
      rw [steps_succ_of_step δ n (h c e hs)]
      exact ih hc

/-- If the table never stops, a machine that follows it never halts. -/
theorem not_halts_of (h : ∀ c d, move c = some d → TM.step δ (f c) = some (f d)) {x : Config}
    (hx : ¬ Halts trans x) : ¬ Halts δ (f x) := by
  refine not_halts_of_forall δ (fun n => ?_)
  have : ∃ d, run n x = some d := by
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      cases hs : TM.step trans d with
      | none => exact absurd ⟨n, d, hd, hs⟩ hx
      | some e => exact ⟨e, steps_seq trans hd (by simp [TM.steps, hs])⟩
  obtain ⟨d, hd⟩ := this
  exact ⟨f d, steps_of_step h n hd⟩

theorem step_rename {g : St → Q} (h : ∀ q v t, trans q v = some t → δ (g q) v = some (t.1, t.2.1, g t.2.2)) :
    ∀ c d, move c = some d → TM.step δ (renameCfg g c) = some (renameCfg g d) := by
  rintro ⟨l, r, q⟩ d hd
  cases ht : trans q (r 0) with
  | none => simp [TM.step, ht] at hd
  | some t =>
    obtain ⟨w, m, s⟩ := t
    have := h _ _ _ ht
    cases m <;> simp [TM.step, ht] at hd <;> subst hd <;> simp [TM.step, renameCfg, this]

theorem step_mirror {g : St → Q} (h : ∀ q v t, trans q v = some t → δ (g q) v = some (t.1, t.2.1.flip, g t.2.2)) :
    ∀ c d, move c = some d → TM.step δ (mirrorCfg g c) = some (mirrorCfg g d) := by
  rintro ⟨l, r, q⟩ d hd
  cases ht : trans q (r 0) with
  | none => simp [TM.step, ht] at hd
  | some t =>
    obtain ⟨w, m, s⟩ := t
    have := h _ _ _ ht
    cases m <;> simp [TM.step, ht] at hd <;> subst hd <;> simp [TM.step, mirrorCfg, this, Dir.flip]
    exact (cons_head_tail l).symm

end Follow

macro "table" : tactic => `(tactic| (intro q v t h; cases q <;> cases v <;> cases h <;> rfl))

theorem step_89727 : ∀ c d, move c = some d → TM.step H89727.trans (renameCfg n89727 c) = some (renameCfg n89727 d) :=
  step_rename (by table)
theorem step_71717 : ∀ c d, move c = some d → TM.step H71717 (mirrorCfg n71717 c) = some (mirrorCfg n71717 d) :=
  step_mirror (by table)
theorem step_87823 : ∀ c d, move c = some d → TM.step H87823 (renameCfg n87823 c) = some (renameCfg n87823 d) :=
  step_rename (by table)
theorem step_149064 : ∀ c d, move c = some d → TM.step H149064 (renameCfg n149064 c) = some (renameCfg n149064 d) :=
  step_rename (by table)

/-- **Every run of the table is a run of each of the four machines**, so the group rules hold for them. -/
theorem steps_89727 {n : Nat} {c d : Config} (h : run n c = some d) :
    TM.steps H89727.trans n (renameCfg n89727 c) = some (renameCfg n89727 d) := steps_of_step step_89727 n h
theorem steps_71717 {n : Nat} {c d : Config} (h : run n c = some d) :
    TM.steps H71717 n (mirrorCfg n71717 c) = some (mirrorCfg n71717 d) := steps_of_step step_71717 n h
theorem steps_87823 {n : Nat} {c d : Config} (h : run n c = some d) :
    TM.steps H87823 n (renameCfg n87823 c) = some (renameCfg n87823 d) := steps_of_step step_87823 n h
theorem steps_149064 {n : Nat} {c d : Config} (h : run n c = some d) :
    TM.steps H149064 n (renameCfg n149064 c) = some (renameCfg n149064 d) := steps_of_step step_149064 n h

theorem stop {c : Config} (h : move c = none) : (c.st = .E ∨ c.st = .G) ∧ c.r 0 = true := by
  obtain ⟨l, r, q⟩ := c
  cases hv : r 0 <;> cases q <;> simp [TM.step, U89727.trans, hv] at h ⊢

/-- **At a stop one machine of the pair halts and the other goes on.** -/
theorem stop_A {c : Config} (h : move c = none) :
    (TM.step H89727.trans (renameCfg n89727 c) = none ∧ TM.step H71717 (mirrorCfg n71717 c) ≠ none) ∨
    (TM.step H71717 (mirrorCfg n71717 c) = none ∧ TM.step H89727.trans (renameCfg n89727 c) ≠ none) := by
  obtain ⟨hs, hv⟩ := stop h
  rcases hs with hs | hs
  · exact Or.inl ⟨by simp [TM.step, renameCfg, hs, hv, n89727, H89727.trans],
      by simp [TM.step, mirrorCfg, hs, hv, n71717, H71717]⟩
  · exact Or.inr ⟨by simp [TM.step, mirrorCfg, hs, hv, n71717, H71717],
      by simp [TM.step, renameCfg, hs, hv, n89727, H89727.trans]⟩
theorem stop_E {c : Config} (h : move c = none) :
    (TM.step H87823 (renameCfg n87823 c) = none ∧ TM.step H149064 (renameCfg n149064 c) ≠ none) ∨
    (TM.step H149064 (renameCfg n149064 c) = none ∧ TM.step H87823 (renameCfg n87823 c) ≠ none) := by
  obtain ⟨hs, hv⟩ := stop h
  rcases hs with hs | hs
  · exact Or.inl ⟨by simp [TM.step, renameCfg, hs, hv, n87823, H87823],
      by simp [TM.step, renameCfg, hs, hv, n149064, H149064]⟩
  · exact Or.inr ⟨by simp [TM.step, renameCfg, hs, hv, n149064, H149064],
      by simp [TM.step, renameCfg, hs, hv, n87823, H87823]⟩

/-- Step 25 of `H71717` from blank tape is step 11 of the table from `A` on blank tape. -/
theorem merge : ∃ c, run 11 (blankCfg .A) = some c ∧ TM.steps H71717 25 (blankCfg .A) = some (mirrorCfg n71717 c) := by
  refine ⟨_, rfl, ?_⟩
  simp [TM.steps, TM.step, H71717, blankCfg, mirrorCfg, n71717, tail_cons, cons_zero, tail_blank, show blank 0 = false from rfl]
  exact cons_false_blank

/-- **For the pair with start A: neither halts exactly when the table never stops.** -/
theorem neither_halts_A : (¬ H89727.HaltsFromBlank ∧ ¬ Halts H71717 (blankCfg .A)) ↔ ¬ Halts trans (blankCfg .A) := by
  obtain ⟨c, h1, h2⟩ := merge
  have e1 := halts_iff_of_steps' trans h1
  have e2 := halts_iff_of_steps' H71717 h2
  have e3 : H89727.HaltsFromBlank ↔ Halts H89727.trans (renameCfg n89727 c) :=
    halts_iff_of_steps' H89727.trans (steps_89727 h1)
  rw [e1, e2, e3]
  constructor
  · rintro ⟨a, b⟩ ⟨n, d, hd, hs⟩
    rcases stop_A hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact a ⟨n, _, steps_89727 hd, h⟩
    · exact b ⟨n, _, steps_71717 hd, h⟩
  · exact fun h => ⟨not_halts_of step_89727 h, not_halts_of step_71717 h⟩

/-- **For the pair with start E: neither halts exactly when the table never stops.** -/
theorem neither_halts_E : (¬ Halts H87823 (blankCfg .A) ∧ ¬ Halts H149064 (blankCfg .A)) ↔ ¬ Halts trans (blankCfg .E) := by
  constructor
  · rintro ⟨a, b⟩ ⟨n, d, hd, hs⟩
    rcases stop_E hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact a ⟨n, _, steps_87823 hd, h⟩
    · exact b ⟨n, _, steps_149064 hd, h⟩
  · exact fun h => ⟨not_halts_of step_87823 h, not_halts_of step_149064 h⟩

end Link
