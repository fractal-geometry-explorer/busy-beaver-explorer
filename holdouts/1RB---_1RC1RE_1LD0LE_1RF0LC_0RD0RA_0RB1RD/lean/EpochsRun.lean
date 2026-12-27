import Epochs

/-!
# No halt in the first 10^140,359,000 steps, for the four machines of this table

`2^27` epochs by the leaps of `Epochs.lean` (134,217,728 of them, each two or more steps of the stack map
`phi`), evaluated by `native_decide`, which trusts the compiler.  Check with `check_big.sh`, which loads the compiled
code.  The counter then has more than 70 million digits.
-/

namespace H47099

open TM

/-- A halt of 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD from blank tape comes after more than 10^140,359,000 steps. -/
theorem long78977 {N : Nat} {ch : Cfg H78977.St} (hN : TM.steps H78977.trans N (blankCfg .A) = some ch)
    (hh : TM.step H78977.trans ch = none) : 10 ^ (2 * 70179500) < N :=
  time78977 (by native_decide : far 27 8 70179500 = true) hN hh

/-- A halt of 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- from blank tape comes after more than 10^140,359,000 steps. -/
theorem long47099 {N : Nat} {ch : Cfg H47099.St} (hN : TM.steps trans N (blankCfg .A) = some ch)
    (hh : TM.step trans ch = none) : 10 ^ (2 * 70179500) < N :=
  time47099 (by native_decide : far 27 4 70179500 = true) hN hh

/-- A halt of 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- from blank tape comes after more than 10^140,359,000 steps. -/
theorem long116343 {N : Nat} {ch : Cfg H116343.St} (hN : TM.steps H116343.trans N (blankCfg .A) = some ch)
    (hh : TM.step H116343.trans ch = none) : 10 ^ (2 * 70179500) < N :=
  time116343 (by native_decide : far 27 28 70179500 = true) hN hh

/-- A halt of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- from blank tape comes after more than 10^140,359,000 steps. -/
theorem long145615 {N : Nat} {ch : Cfg H145615.St} (hN : TM.steps H145615.trans N (blankCfg .A) = some ch)
    (hh : TM.step H145615.trans ch = none) : 10 ^ (2 * 70179500) < N :=
  time145615 (by native_decide : far 27 12 70179500 = true) hN hh

end H47099
