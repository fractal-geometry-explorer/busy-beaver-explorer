import StackTime

/-!
# Halting time of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---, by compiled evaluation

`StackTime.lean`'s check run for 1,500,000 steps of `phi` from `[(12, 3)]`, evaluated by `native_decide` (trusts the
compiler; checked with `check_big.sh`, which loads the compiled code of the stack map). Level 1 then has 1,221,243 bits.
-/

namespace H47099

set_option exponentiation.threshold 100000000 in
/-- Compiled evaluation: a halt of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- from blank tape takes more than
2^1221241 steps. -/
theorem halt_time145615_native {N : Nat} {ch : TM.Cfg H145615.St}
    (hN : TM.steps H145615.trans N (TM.blankCfg H145615.St.A) = some ch)
    (hh : TM.step H145615.trans ch = none) : 2 ^ 1221241 < N :=
  halt_time145615_of (K := 1500000) (by native_decide) hN hh

end H47099
