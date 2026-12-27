import Walk

/-!
# 1,048,576 rounds of the walk

1,048,576 rounds (`far_bound`, Walk.lean), evaluated by `native_decide`.
After them the counter is at least 520,000 and the number at least `2^613300`, so 519,996 more rounds are safe.
-/

namespace H9785

/-- The walk makes 1,568,572 rounds without a halt, and the machine does not halt in its first `2^1833261` steps,
more than `10^551866`. -/
theorem million_rounds : (∀ n, n ≤ 1568572 → orbit n ≠ none) ∧ ∃ c, TM.steps trans (2 ^ 1833261) init = some c :=
  far_bound (t := 16) (C := 520000) (F := 613300) (by native_decide) 43333 (by decide)

#print axioms million_rounds

end H9785
