import FarRun

/-!
# 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---: no halt in the first 10^2500 steps

The replay of `FastRun.lean` from the start in state D, to a configuration with 10^1250 plain carries ahead.  Checked
with compiled code loaded (`check_far.sh`), up to ten minutes.
-/

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 3000 in
/-- 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- does not halt in the first 10^2500 steps from blank tape. -/
theorem H131775.far_run_big : ∃ c, TM.steps H131775.trans (10 ^ 2500) (TM.blankCfg .A) = some c :=
  H131775.runs_of_mirror (H83065.far (n := 1000000) (K := 10 ^ 1250) H83065.startD_reach (by native_decide) (by decide +kernel))

#print axioms H131775.far_run_big
