import EraClasses

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB: no halt in the first 10^105 steps

All flat two-block tapes with a second block below `2^120` lead to a flat two-block tape again.
-/

namespace H110453.Run

theorem classes : checkAll 110 = true := by native_decide

theorem no_halt_10_105 : ∃ c, steps (10 ^ 105) init = some c :=
  no_halt 110 _ classes (by decide)

end H110453.Run
