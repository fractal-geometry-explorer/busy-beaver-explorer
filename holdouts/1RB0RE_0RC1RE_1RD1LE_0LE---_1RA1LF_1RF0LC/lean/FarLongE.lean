import Far
import WallTree

/-! The long run of `WallTree.lean` for `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`: 1,779,907 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace Kin18046

open TM

/-- **No halt in the first 10^20000 steps** from blank tape. -/
theorem no_halt_long_180268 : ∀ t, t ≤ 10 ^ 20000 → ∃ c, TM.steps H180268 t (blankCfg S6.A) = some c :=
  runs_rename H180268 f1 rename1 (q := .E) (H18046.tree_ok (k := 2000000) (by simp [H18046.Good, H18046.wE]) H18046.reach_wE (by native_decide))

end Kin18046

#print axioms Kin18046.no_halt_long_180268
