import Fast

/-!
# Long runs without a halt

`drive` counts the machine steps exactly, so each bound is one evaluation.  `runs_kernel` uses Lean's kernel alone,
`runs_native` the compiled evaluator.  `FastLong.lean` has the longest bound.
-/

namespace H39050.Fast

open TM

set_option maxRecDepth 1000000 in
/-- No halt in the first 10^6 steps, by the kernel alone. -/
theorem runs_kernel : ∃ c, steps (10 ^ 6) init = some c :=
  runs_of_fast (f := 10000) (by decide +kernel)

/-- No halt in the first 10^120 steps. -/
theorem runs_native : ∃ c, steps (10 ^ 120) init = some c :=
  runs_of_fast (f := 1000000) (by native_decide)

end H39050.Fast
