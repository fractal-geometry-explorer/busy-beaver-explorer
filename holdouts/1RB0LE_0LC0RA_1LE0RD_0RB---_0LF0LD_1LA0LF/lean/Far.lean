import FarLink

/-! # 20,000 rounds in compiled code

Machine: 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF.  Check with `check_big.sh` (about four minutes).
-/

namespace P36869

theorem far_ok : far 1000000 20000 (10 ^ 11000) b9 = true := by native_decide

/-- **The machine is still running after `10 ^ 11000` steps.** -/
theorem runs_far : ∃ c, L36869.steps (10 ^ 11000) H36869.init = some c := still_running far_ok

end P36869
