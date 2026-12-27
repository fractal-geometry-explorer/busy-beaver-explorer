import FastSound

/-! # Past 10^100000 steps in compiled code

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  Check with `check_big.sh` (about seven minutes, 3 GB).
-/

namespace Q175626

/-- **The machine is still running after `3 * 10 ^ 100000` steps.** -/
theorem runs_far : ∃ c, H175626.steps (3 * 10 ^ 100000) H175626.init = some c :=
  still_running (T := 2 ^ 400000) (f := 10000000) (by native_decide)

end Q175626
