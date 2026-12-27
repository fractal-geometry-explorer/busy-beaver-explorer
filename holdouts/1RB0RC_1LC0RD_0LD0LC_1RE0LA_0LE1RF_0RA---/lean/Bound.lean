import Jump

/-! # No halt in the first 1.6 · 10^122 steps

From the sample point at step 5,477 (`Never.start`), the checker `drive` of `Jump.lean` runs 539,178 checked
moves: whole-cycle moves `Pj` where their least gaps hold, single sweeps `step1` elsewhere (every collision, overflow
and turn at the left end).  This covers the first 1,008 rounds (overflows), as `py/jumpcheck.py` shows round by round
against `py/accel.py`.  Every move is proved (`drive_sound`), and its step count is a lower bound, so the machine has
not halted after `bound` steps.  The run is checked with `native_decide`, by `check_long.sh`
(compiled code, 20 seconds for the run; about 2 minutes without it); it is not part of `check.sh`. -/

namespace H144992

open TM

def st0 : Nat × Toks := canon 0 [(T0, 0)]

/-- Run the checker for `fuel` moves and compare its step count with `b`. -/
def runOK (fuel b : Nat) : Bool :=
  match drive (tab 180) fuel st0.1 st0.2 5477 with
  | some (_, _, N) => decide (b ≤ N)
  | none => false

theorem runOK_true : runOK 539178 (16 * 10 ^ 121) = true := by native_decide

theorem start_SC : ReachN init (SC st0.1 st0.2) 5477 := by
  refine ⟨5477, Nat.le_refl _, ?_⟩
  have : SC st0.1 st0.2 = Sample (app T0 blank) := by
    have e := canon_spec 0 [(T0, 0)]
    simp only [SC, st0]
    rw [← e]
    rfl
  rw [this]; exact start

theorem runs_of_runOK (fuel b : Nat) (h : runOK fuel b = true) : ∃ c, steps b init = some c := by
  unfold runOK at h
  split at h
  · rename_i g ts N e
    have hb : b ≤ N := of_decide_eq_true h
    obtain ⟨t, ht, e2⟩ := drive_sound (tab 180) (tab_ok 180) fuel st0.1 st0.2 5477 g ts N start_SC e
    obtain ⟨k, rfl⟩ : ∃ k, t = b + k := ⟨t - b, by omega⟩
    exact TM.steps_le trans e2
  · cases h

/-- **From the blank tape, the machine runs at least `16 · 10^121` steps without halting.** -/
theorem runs_bound : ∃ c, steps (16 * 10 ^ 121) init = some c := runs_of_runOK _ _ runOK_true

end H144992

#print axioms H144992.runs_bound
