import Fast

/-! Long runs of the checked simulator from blank tape.  Hand-written. -/

namespace H70273

open TM

/-- No halt in the first `2^99` steps, by the kernel. -/
theorem runs_kernel : ∃ c, steps (2 ^ 99) init = some c :=
  runs_of_reaches (k := 2000) (by decide +kernel)

/-- No halt in the first `2^1593` steps, by compiled code. -/
theorem runs_native : ∃ c, steps (2 ^ 1593) init = some c :=
  runs_of_reaches (k := 100000) (by native_decide)

end H70273
