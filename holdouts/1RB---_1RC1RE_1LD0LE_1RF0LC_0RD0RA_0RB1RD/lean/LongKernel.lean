import Epochs

/-!
# No halt in the first 10^17120 steps, by Lean's kernel alone, for the four machines of this table

`2^14 = 16,384` epochs by the leaps of `Epochs.lean`.  `EpochsRun.lean` goes much further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H47099.LongKernel

open TM

/-- A halt of 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD from blank tape comes after more than 10^17120 steps. -/
theorem time_kernel78977 {N : Nat} {ch : Cfg H78977.St} (hN : TM.steps H78977.trans N (blankCfg .A) = some ch)
    (hh : TM.step H78977.trans ch = none) : 10 ^ (2 * 8560) < N :=
  time78977 (by decide +kernel : far 14 8 8560 = true) hN hh

/-- A halt of 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- from blank tape comes after more than 10^17120 steps. -/
theorem time_kernel47099 {N : Nat} {ch : Cfg H47099.St} (hN : TM.steps trans N (blankCfg .A) = some ch)
    (hh : TM.step trans ch = none) : 10 ^ (2 * 8560) < N :=
  time47099 (by decide +kernel : far 14 4 8560 = true) hN hh

/-- A halt of 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- from blank tape comes after more than 10^17120 steps. -/
theorem time_kernel116343 {N : Nat} {ch : Cfg H116343.St} (hN : TM.steps H116343.trans N (blankCfg .A) = some ch)
    (hh : TM.step H116343.trans ch = none) : 10 ^ (2 * 8560) < N :=
  time116343 (by decide +kernel : far 14 28 8560 = true) hN hh

/-- A halt of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- from blank tape comes after more than 10^17120 steps. -/
theorem time_kernel145615 {N : Nat} {ch : Cfg H145615.St} (hN : TM.steps H145615.trans N (blankCfg .A) = some ch)
    (hh : TM.step H145615.trans ch = none) : 10 ^ (2 * 8560) < N :=
  time145615 (by decide +kernel : far 14 12 8560 = true) hN hh

end H47099.LongKernel
