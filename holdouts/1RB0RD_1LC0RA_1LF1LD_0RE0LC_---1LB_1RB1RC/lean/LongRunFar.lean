import LongRun

/-!
# 10^58 steps

As in `LongRun.lean`, with 2^96 sweeps: a table of about 50 million entries is made and checked for each of the two
machines.  Check it with `check_big.sh`, which loads compiled code (about 5 GB of
memory, a few minutes).
-/

namespace H74982

open TM

set_option maxHeartbeats 0 in
/-- 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC does not halt in the first 10^58 steps from blank tape. -/
theorem long_run_far : ∃ c, steps (10 ^ 58) init = some c :=
  main_long 96 316 2690836172 _ .b (by native_decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
/-- 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC does not halt in the first 10^58 steps from blank tape. -/
theorem twin_long_run_far : ∃ c, TM.steps H132695.trans (10 ^ 58) (blankCfg H132695.St.A) = some c :=
  twin_long 96 315 136869 _ .a (by native_decide) (by decide) (by decide +kernel) (by decide +kernel)

end H74982

#print axioms H74982.long_run_far
#print axioms H74982.twin_long_run_far
