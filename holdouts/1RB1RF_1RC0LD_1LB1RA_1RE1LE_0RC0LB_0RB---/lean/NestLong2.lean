import NestFast

/-! The long run of `NestFast.lean` for 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---: 9,000,017 times `fast`, about three minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65352

open TM

/-- **No halt in the first 10^103,000 steps** of 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD--- from blank tape. -/
theorem sister2_no_halt_long : ∀ t, t ≤ 10 ^ 103000 → ∃ c, TM.steps sis2 t (blankCfg .A) = some c :=
  sister2_far (K := 9000017) (by native_decide)

end H65352
