import Far

/-!
# No halt in the first 10^27 steps

10,000,000,000 applications of `GA` from blank tape, followed by compiled code with the step count of `Far.lean`.
Checked by `check_far.sh`, which loads the compiled code; without that it would take hours.
-/

namespace H140043

open TM

/-- The sum over 10^10 applications of `GA`, in units of 2^32 steps. -/
theorem go_1e10 : Nat.blt 232830643653869629 (go 10000000000 [1] [] 0) = true := by native_decide

/-- **No halt in the first 10^27 steps from blank tape.** -/
theorem runs_1e27 : ∃ c, steps (10 ^ 27) init = some c :=
  no_halt_upto _ _ _ go_1e10 (by decide)

#print axioms runs_1e27

end H140043
