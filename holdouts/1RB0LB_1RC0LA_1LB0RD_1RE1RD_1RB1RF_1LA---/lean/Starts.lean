import FastPass

/-!
# The two runs of this table

This machine starts in state A.  The holdout 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC--- is the same table with its states renamed,
started in state B (`twin_steps`).  `short_run_A` and `short_run_B` are first long runs by the kernel alone; `LongBound.lean` goes much
further with compiled code.
-/

set_option autoImplicit false

namespace H104106

open TM

/-- The first visits: one gap 1 after 8 steps from state A, no gap after 3 steps from state B. -/
def startA : R := [(1, 1)]
def startB : R := []

theorem at_A : Run 0 init (rec (flat startA)) := ⟨8, Nat.zero_le _, rfl⟩
theorem at_B : Run 0 (blankCfg .B) (rec (flat startB)) := ⟨3, Nat.zero_le _, rfl⟩

/-- The shortest cycle: while the rest of the list takes one pass, the run of gaps 3 in front of it gains 18. -/
def firstRules : List Rule := [⟨[(1, 2), (3, 7), (5, 1), (3, 22), (2, 2)], 100, 1, 18⟩]

/-- 300 leaps from each start, by the kernel alone. -/
theorem short_run_A : ∃ c, steps (2 ^ 60) init = some c :=
  no_halt_of_run (rs := firstRules) (m := 10) (n := 300) at_A (by decide +kernel) (by decide +kernel)

theorem short_run_B : ∃ c, steps (2 ^ 60) (blankCfg .B : Config) = some c :=
  no_halt_of_run (rs := firstRules) (m := 10) (n := 300) at_B (by decide +kernel) (by decide +kernel)

/-! ## The twin -/

/-- The table of 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---. -/
def twin : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .R, .A)
  | .C, true => some (false, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .R, .D)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .R, .F)
  | .F, false => some (true, .L, .C)
  | .F, true => none

/-- States of this machine to states of the twin. -/
def φ : St → St
  | .A => .C
  | .B => .A
  | .C => .B
  | q => q

theorem is_twin (q : St) (b : Bool) : twin (φ q) b = (trans q b).map (fun t => (t.1, t.2.1, φ t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- **The twin from blank tape is this table started in state B**, step by step. -/
theorem twin_steps (n : Nat) (c : Config) : TM.steps twin n (renameCfg φ c) = (steps n c).map (renameCfg φ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [steps, TM.steps, TM.steps, step_renameCfg trans twin φ is_twin c]
    cases TM.step trans c with
    | none => rfl
    | some c' => exact ih c'

theorem twin_run {n : Nat} (h : ∃ c, steps n (blankCfg .B : Config) = some c) : ∃ c, TM.steps twin n (blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  exact ⟨renameCfg φ c, by rw [show (blankCfg .A : Config) = renameCfg φ (blankCfg .B) from rfl, twin_steps, h]; rfl⟩

end H104106

#print axioms H104106.rec_pass
#print axioms H104106.checkRules_valid
#print axioms H104106.short_run_A
#print axioms H104106.short_run_B
#print axioms H104106.twin_run
