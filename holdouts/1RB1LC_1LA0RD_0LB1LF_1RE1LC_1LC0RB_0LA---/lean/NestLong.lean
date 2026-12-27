import NestFast

/-! The long run of `NestFast.lean` for 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---: 9,754,155 times `fast`, about two minutes of
compiled code (`check_nest_long.sh`); not part of `check.sh`. -/

namespace H65944

open TM

/-- **No halt in the first 10^200,000 steps** of 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA--- from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 200000 → ∃ c, steps t init = some c :=
  lead_far (K := 9754155) (by native_decide)

end H65944
