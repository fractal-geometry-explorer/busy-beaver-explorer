import NestFast

/-! The long run of `NestFast.lean` for 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---: 9,000,003 times `fast`, about three minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65352

open TM

/-- **No halt in the first 10^103,000 steps** of 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB--- from blank tape. -/
theorem sister1_no_halt_long : ∀ t, t ≤ 10 ^ 103000 → ∃ c, TM.steps sis1 t (blankCfg .A) = some c :=
  sister1_far (K := 9000003) (by native_decide)

end H65352
