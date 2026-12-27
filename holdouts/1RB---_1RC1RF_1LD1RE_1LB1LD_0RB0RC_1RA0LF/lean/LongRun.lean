import Runs

/-!
# Long runs of the four holdouts with this table

None of the four machines halts in its first `2^258047` steps (more than `10^77679`), by the compiled program of
`TM/DigitWord.lean` (`native_decide`, see `check_long.sh`).  Hand-written.
-/

namespace H98843B

open TM

/-- **1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF** does not halt in its first `2^258047` steps. -/
theorem runs_A : ∃ c, H98843.steps (2 ^ 258047) H98843.init = some c :=
  from_A (k := 58) (T := 258047) (by native_decide)

/-- **1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD** does not halt in its first `2^258047` steps. -/
theorem runs_F : ∃ c, TM.steps startF (2 ^ 258047) (blankCfg .A) = some c :=
  from_F (k := 59) (T := 258047) (by native_decide)

/-- **1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---** does not halt in its first `2^258047` steps. -/
theorem runs_B : ∃ c, TM.steps startB (2 ^ 258047) (blankCfg .A) = some c :=
  from_B (k := 60) (T := 258047) (by native_decide)

/-- **1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---** does not halt in its first `2^258047` steps. -/
theorem runs_D : ∃ c, TM.steps startD (2 ^ 258047) (blankCfg .A) = some c :=
  from_D (k := 63) (T := 258047) (by native_decide)

end H98843B
