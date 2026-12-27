import FarLink

/-! # 20,000 rounds in compiled code

Machine: 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---.  Check with `check_big.sh` (about four minutes).  The rounds are the
twin's, so the same program is run.
-/

namespace Q83189

/-- **The machine is still running after `10 ^ 11000` steps.** -/
theorem runs_far : ∃ c, K83189.steps (10 ^ 11000) H83189.init = some c :=
  still_running (f := 1000000) (k := 20000) (by native_decide)

end Q83189
