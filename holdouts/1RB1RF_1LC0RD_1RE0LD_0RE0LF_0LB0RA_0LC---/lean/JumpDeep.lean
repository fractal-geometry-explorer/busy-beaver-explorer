import Jump

/-! # 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---: no halt in the first 10^100 steps

Checked by `check_deep.sh`, which loads compiled code; about a minute. -/

namespace H27281.Jump

/-- **No halt in the first 10^100 steps**, by compiled evaluation (`native_decide`). -/
theorem runs_deep : ∃ c, steps (10 ^ 100) init = some c := runs 1000000000 (by native_decide)

end H27281.Jump
