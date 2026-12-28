import Rounds
/-!
# 12,352 rounds on runs of digits

The run of `Rounds.lean`, evaluated by compiled code (about 2 minutes).  Not in `check.sh`: `lean/check_rounds.sh`.
-/

namespace H65140.RoundMap

open TM

theorem far_native : far 12352 3000 = true := by native_decide

/-- No halt in the first `10^(10^3000)` steps.  (`e` is a variable of its own, so that nobody writes `10 ^ e` out.) -/
theorem no_halt_far (e : Nat) (he : e = 10 ^ 3000) (n : Nat) (hn : n ≤ 10 ^ e) : ∃ c, steps n init = some c :=
  runs_of_far far_native e he n hn

end H65140.RoundMap
#print axioms H65140.RoundMap.no_halt_far
