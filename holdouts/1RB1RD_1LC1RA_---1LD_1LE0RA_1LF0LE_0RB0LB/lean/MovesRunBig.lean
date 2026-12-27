import MovesRun

/-!
# 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB: no halt in 10^23 steps

The start is visit 9,312, just after the last event of the run, with one word `0100` and 9,335 bits behind it. The first four
chunks come back after 2^26 rows `d, e, e, d, b`, and 760 such rounds are run: 2.04·10^11 visits. Checked by `check_big.sh` (about 16 minutes).
-/

namespace H44742

theorem no_halt_23 : ∃ c, steps (10 ^ 23) init = some c :=
  no_halt (s := 425379879) (chunks := 60) (m := 4) (k := 760) (by native_decide)

end H44742
#print axioms H44742.no_halt_23
