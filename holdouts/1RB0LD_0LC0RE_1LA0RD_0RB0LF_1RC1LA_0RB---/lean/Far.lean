import Front
import TM.FrontFar

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---: 8,000 rounds in compiled code

An instance of `tools/lean/TM/FrontFar.lean`, written by `tools/py/bbtools/front_end.py`.  Check it with `check_big.sh`
(about eight minutes).
-/

namespace H55410.Far

open TM TM.Push TM.Front H55410.Push H55410.Front

/-- **The machine is still running after `10 ^ 4700` steps** (`native_decide`). -/
theorem runs_far : ∃ c, TM.steps trans (10 ^ 4700) (blankCfg .A) = some c :=
  steps_of_mir <| far_bound rows (.inr rfl) cbase one_ok start (k := 8000) (f := 1000000) (by native_decide)

end H55410.Far
