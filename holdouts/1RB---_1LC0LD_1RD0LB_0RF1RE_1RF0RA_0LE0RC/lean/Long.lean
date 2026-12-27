import Width

/-!
# 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC: no halt in the first 2^163000 steps

3,000,000 rules of the stack model from the first stage are defined and end at a stage of width at least `2^163000`
(`native_decide`, with compiled code: `check_long.sh`, about a minute, 7 GB of memory).  By `runs_of_reachW` the
machine runs that many steps from blank tape without halting: more than 10^49,067 steps.
-/

namespace H99408

open TM

theorem no_halt_long : ∀ t, t ≤ 2 ^ 163000 → ∃ c, steps t init = some c :=
  runs_of_reachW (n := 3000000) (by native_decide)

end H99408
