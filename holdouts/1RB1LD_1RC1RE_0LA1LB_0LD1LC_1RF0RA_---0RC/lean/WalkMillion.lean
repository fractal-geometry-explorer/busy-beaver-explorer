import Walk

/-!
# 1,048,576 rounds of the walk

1,048,576 rounds (`far_bound`, Walk.lean), evaluated by `native_decide`.
After them the counter is at least 346,000 and the number at least `2^435100`, so 345,999 more rounds are safe.
-/

namespace H91443

/-- The walk makes 1,394,575 rounds without a halt, and the machine does not halt in its first `2^1156544` steps,
more than `10^348154`. -/
theorem million_rounds : (∀ n, n ≤ 1394575 → orbit n ≠ none) ∧ ∃ c, TM.steps trans (2 ^ 1156544) init = some c :=
  far_bound (t := 16) (C := 346000) (F := 435100) (by native_decide) 11931 (by decide)

#print axioms million_rounds

end H91443
