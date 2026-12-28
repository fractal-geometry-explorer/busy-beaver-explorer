import WallTree

/-! The long run of `WallTree.lean` for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`: 1,776,879 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace H18046

open TM

/-- **No halt in the first 10^20000 steps** from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 20000 → ∃ c, TM.steps trans t (blankCfg .A) = some c :=
  tree_ok (k := 2000000) (by simp [Good, w0]) reach_w0 (by native_decide)

end H18046

#print axioms H18046.no_halt_long
