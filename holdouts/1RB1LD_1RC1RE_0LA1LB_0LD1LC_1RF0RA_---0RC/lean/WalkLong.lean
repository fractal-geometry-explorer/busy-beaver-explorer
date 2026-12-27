import Walk

/-!
# 2,147,483,648 rounds of the walk

2,147,483,648 rounds (`far_bound`, Walk.lean), evaluated by `native_decide` with compiled code loaded: `check_long.sh`.
After them the counter is at least 715,000,000 and the number at least `2^891286000`, so 714,999,988 more rounds are safe.
-/

namespace H91443

-- the evaluated run can use up the default work limit
set_option maxHeartbeats 0 in
/-- The walk makes 2,862,483,636 rounds without a halt, and the machine does not halt in its first `2^2374296128` steps,
more than `10^714734353`. -/
theorem long_walk : (∀ n, n ≤ 2862483636 → orbit n ≠ none) ∧ ∃ c, TM.steps trans (2 ^ 2374296128) init = some c :=
  far_bound (t := 27) (C := 715000000) (F := 891286000) (by native_decide) 24655172 (by decide)

#print axioms long_walk

end H91443
