import Fast

/-!
# 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA: 2·10^12 steps without a halt

A million passes of the fast program of Fast.lean, evaluated with `native_decide`.  Check with `check_long.sh`, which
loads compiled code (about 13 minutes; the interpreter would take hours).
-/

namespace H98995

/-- The machine runs at least 2·10^12 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps 2000000000000 init = some c :=
  far (L := 1000000) (by native_decide)

end H98995
