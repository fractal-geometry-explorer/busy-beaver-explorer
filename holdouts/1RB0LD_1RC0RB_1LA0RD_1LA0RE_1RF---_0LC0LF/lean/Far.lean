import FarLink

/-! # 500,000 rounds in compiled code

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF.  Check with `check_big.sh` (about 17 minutes).
-/

namespace P17826

theorem far_ok : far 1000000 500000 (10 ^ 229000) b13 = true := by native_decide

/-- **The machine is still running after `10 ^ 229000` steps.** -/
theorem runs_far : ∃ c, D17826.steps (10 ^ 229000) H17826.init = some c := still_running far_ok

end P17826
#print axioms P17826.runs_far
