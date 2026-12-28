import Fast

/-!
# No halt in the first 10^24 steps

`farF` with 10^8 passes, evaluated by `native_decide` with compiled code loaded (`check_fast.sh`).
-/

namespace BB6c

open TM

theorem fast_run : farF 100000000 (10 ^ 24) = true := by native_decide

/-- **The machine makes 10^24 steps from blank tape without a halt.** -/
theorem no_halt_24 : ∃ c, steps (10 ^ 24) init = some c := farF_sound fast_run

end BB6c
