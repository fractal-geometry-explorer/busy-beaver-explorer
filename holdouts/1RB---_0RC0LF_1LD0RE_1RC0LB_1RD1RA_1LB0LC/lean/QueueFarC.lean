import QueueRun

/-! # No halt in the first 10^30 steps, started in state C

This is `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` in a mirror (`Siblings.lean`). The run of `QueueBlank.lean` with 18,000,000 cycles in place of
1,000,000, by compiled evaluation (`native_decide`). Check with `check_far.sh`. -/

namespace H29687

open TM

theorem far30_C : ∃ c, steps (10 ^ 30) (blankCfg .C) = some c :=
  countsTo_spec (goal := 21551587) (r := 18000000) (by native_decide)

end H29687

#print axioms H29687.far30_C
