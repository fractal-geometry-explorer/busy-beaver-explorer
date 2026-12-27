import FarRun

/-!
# 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---: no halt in the first 10^2500 steps

The replay of `FastRun.lean` from the start in state A, to a configuration with 10^1250 plain carries ahead.  Checked
with compiled code loaded (`check_far.sh`), up to ten minutes.
-/

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 3000 in
/-- 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- does not halt in the first 10^2500 steps from blank tape. -/
theorem H83065.far_run_big : ∃ c, TM.steps H83065.trans (10 ^ 2500) (TM.blankCfg .A) = some c :=
  H83065.far (n := 1000000) (K := 10 ^ 1250) H83065.start_reach (by native_decide) (by decide +kernel)

#print axioms H83065.far_run_big
