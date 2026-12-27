import Fast

/-!
# 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB: 10^12 steps without a halt

1,750,000 round trips by the program of Fast.lean, evaluated with `native_decide`.  Check with `check_long.sh`, which
loads compiled code (about 10 minutes).
-/

namespace H696

/-- The machine runs at least 10^12 steps from blank tape without a halt. -/
theorem blank_runs_long : ∃ c, steps 1000000000000 init = some c :=
  far (L := 1750000) (by native_decide)

end H696
