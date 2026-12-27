import Far

/-! The long run of `Count.lean` for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`: 173,143 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace H18046

open TM

/-- **No halt in the first 10^2000 steps** from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 2000 → ∃ c, TM.steps trans t (blankCfg .A) = some c :=
  far_ok (k := 173143) reach_w0 (by native_decide)

end H18046
