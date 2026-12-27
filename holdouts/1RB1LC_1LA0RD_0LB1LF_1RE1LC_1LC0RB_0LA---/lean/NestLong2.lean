import NestFast

/-! The long run of `NestFast.lean` for 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---: 9,758,591 times `fast`, about two minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65944

open TM

/-- **No halt in the first 10^200,000 steps** of 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB--- from blank tape. -/
theorem no_halt_long2 : ∀ t, t ≤ 10 ^ 200000 → ∃ c, TM.steps sis2 t (blankCfg .A) = some c :=
  sister2_far (K := 9758591) (by native_decide)

end H65944
