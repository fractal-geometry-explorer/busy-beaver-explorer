import QueueRun

/-! # No halt in the first 10^30 steps, started in state A

This is this machine. The run of `QueueBlank.lean` with 18,000,000 cycles in place of
1,000,000, by compiled evaluation (`native_decide`). Check with `check_far.sh`. -/

namespace H29687

open TM

theorem far30_A : ∃ c, steps (10 ^ 30) (blankCfg .A) = some c :=
  countsTo_spec (goal := 20834241) (r := 18000000) (by native_decide)

end H29687

#print axioms H29687.far30_A
