import Leap

/-!
# No halt in the first 10^27880 steps, by Lean's kernel alone, for the four machines of this table

`2^15 = 32,768` phases by the leaps of `Leap.lean`.  `LeapRun.lean` goes much further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H103424.LongKernel

open TM

/-- A halt of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- from blank tape comes after more than 10^27880 steps. -/
theorem time_kernel103424 {N : Nat} {ch : Cfg St} (hN : TM.steps trans N (blankCfg .A) = some ch)
    (hh : TM.step trans ch = none) : 10 ^ (2 * 13940) < N :=
  time103424 (by decide +kernel : far 15 9 [] 13940 = true) hN hh

/-- A halt of 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA from blank tape comes after more than 10^27880 steps. -/
theorem time_kernel17454 {N : Nat} {ch : Cfg H17454.St} (hN : TM.steps H17454.trans N (blankCfg .A) = some ch)
    (hh : TM.step H17454.trans ch = none) : 10 ^ (2 * 13940) < N :=
  time17454 (by decide +kernel : far 15 11 [6] 13940 = true) hN hh

/-- A halt of 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE--- from blank tape comes after more than 10^27880 steps. -/
theorem time_kernel58362 {N : Nat} {ch : Cfg H58362.St} (hN : TM.steps H58362.trans N (blankCfg .A) = some ch)
    (hh : TM.step H58362.trans ch = none) : 10 ^ (2 * 13940) < N :=
  time58362 (by decide +kernel : far 15 15 [] 13940 = true) hN hh

/-- A halt of 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD--- from blank tape comes after more than 10^27880 steps. -/
theorem time_kernel104936 {N : Nat} {ch : Cfg H104936.St} (hN : TM.steps H104936.trans N (blankCfg .A) = some ch)
    (hh : TM.step H104936.trans ch = none) : 10 ^ (2 * 13940) < N :=
  time104936 (by decide +kernel : far 15 5 [] 13940 = true) hN hh

end H103424.LongKernel
