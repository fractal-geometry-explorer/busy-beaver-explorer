import Width

/-!
# 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB: no halt in the first 2^163000 steps

The sister of 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC (the same table with the states renamed): 3,000,000 rules of
the stack model from its first stage are defined and end at a stage of width at least `2^163000` (`native_decide`,
with compiled code: `check_long.sh`, about a minute, 7 GB of memory).  By `runs_of_reachW2` the sister runs that
many steps from blank tape without halting: more than 10^49,067 steps.
-/

namespace H99408

open TM

theorem sister_no_halt_long : ∀ t, t ≤ 2 ^ 163000 → ∃ c, TM.steps sis t (blankCfg .A) = some c :=
  runs_of_reachW2 (n := 3000000) (by native_decide)

end H99408
