import Walk

/-!
# 4,294,967,296 rounds of the walk

4,294,967,296 rounds (`far_bound`, Walk.lean), evaluated by `native_decide` with compiled code loaded: `check_long.sh`.
After them the counter is at least 2,147,000,000 and the number at least `2^2512394000`, so 2,146,999,992 more rounds are safe.
-/

namespace H9785

-- the evaluated run can use up the default work limit
set_option maxHeartbeats 0 in
/-- The walk makes 6,441,967,288 rounds without a halt, and the machine does not halt in its first `2^7529621323` steps,
more than `10^2266641874`. -/
theorem long_walk : (∀ n, n ≤ 6441967288 → orbit n ≠ none) ∧ ∃ c, TM.steps trans (2 ^ 7529621323) init = some c :=
  far_bound (t := 28) (C := 2147000000) (F := 2512394000) (by native_decide) 178916666 (by decide)

#print axioms long_walk

end H9785
