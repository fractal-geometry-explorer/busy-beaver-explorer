import Blocks

/-! # 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---: no halt in the first 10^1000 steps

Checked by `check_deep.sh`, which loads compiled code; one to two minutes. -/

namespace H149024.Jump

/-- **No halt in the first 10^1000 steps**, by compiled evaluation (`native_decide`) of the program on blocks. -/
theorem runs_deep : ∃ c, steps (10 ^ 1000) init = some c := runs_blocks 4000 1000000000 (by native_decide)

end H149024.Jump
