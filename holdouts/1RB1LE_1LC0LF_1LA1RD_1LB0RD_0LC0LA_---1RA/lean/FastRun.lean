import Fast

/-! Long runs of the checked simulator from blank tape.  Hand-written. -/

namespace H5088

open TM

/-- No halt in the first `2^83` steps, by the kernel. -/
theorem runs_kernel : ∃ c, steps (2 ^ 83) init = some c :=
  runs_of_reaches (k := 15000) (by decide +kernel)

/-- No halt in the first `2^455` steps, by compiled code. -/
theorem runs_native : ∃ c, steps (2 ^ 455) init = some c :=
  runs_of_reaches (k := 300000) (by native_decide)

end H5088
