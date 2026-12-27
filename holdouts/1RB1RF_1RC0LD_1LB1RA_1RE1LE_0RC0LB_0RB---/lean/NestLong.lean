import NestFast

/-! The long run of `NestFast.lean` for 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---: 9,000,027 times `fast`, about three minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65352

/-- **No halt in the first 10^103,000 steps** of 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 103000 → ∃ c, steps t init = some c :=
  lead_far (K := 9000027) (by native_decide)

end H65352
