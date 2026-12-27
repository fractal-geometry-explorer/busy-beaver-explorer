import Front
import TM.FrontFar

/-!
# 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA: 8,000 rounds in compiled code

An instance of `tools/lean/TM/FrontFar.lean`, written by `tools/py/bbtools/front_end.py`.  Check it with `check_big.sh`
(about two minutes).
-/

namespace H139516.Far

open TM TM.Push TM.Front H139516.Push H139516.Front

/-- **The machine is still running after `10 ^ 4700` steps** (`native_decide`). -/
theorem runs_far : ∃ c, TM.steps trans (10 ^ 4700) (blankCfg .A) = some c :=
  steps_of_mir <| far_bound rows (.inr rfl) cbase one_ok start (k := 8000) (f := 1000000) (by native_decide)

end H139516.Far
