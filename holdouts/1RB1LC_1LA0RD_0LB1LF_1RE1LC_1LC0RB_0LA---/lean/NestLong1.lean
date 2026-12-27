import NestFast

/-! The long run of `NestFast.lean` for 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA: 9,751,070 times `fast`, about two minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65944

open TM

/-- **No halt in the first 10^200,000 steps** of 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA from blank tape. -/
theorem no_halt_long1 : ∀ t, t ≤ 10 ^ 200000 → ∃ c, TM.steps sis1 t (blankCfg .A) = some c :=
  sister1_far (K := 9751070) (by native_decide)

end H65944
