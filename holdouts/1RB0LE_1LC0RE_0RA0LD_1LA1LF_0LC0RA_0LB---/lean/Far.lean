import Front
import TM.FrontFar

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---: 8,000 rounds in compiled code

An instance of `tools/lean/TM/FrontFar.lean`, written by `tools/py/bbtools/front_end.py`.  Check it with `check_big.sh`
(about two minutes).
-/

namespace H66280.Far

open TM TM.Push TM.Front H66280.Push H66280.Front

/-- **The machine is still running after `10 ^ 4700` steps** (`native_decide`). -/
theorem runs_far : ∃ c, TM.steps trans (10 ^ 4700) (blankCfg .A) = some c :=
  far_bound rows (.inl rfl) cbase one_ok start (k := 8000) (f := 1000000) (by native_decide)

end H66280.Far
