import Far
import WallTree

/-! The long run of `WallTree.lean` for `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`: 1,774,725 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace Kin18046

open TM

/-- **No halt in the first 10^20000 steps** from blank tape. -/
theorem no_halt_long_C : ∀ t, t ≤ 10 ^ 20000 → ∃ c, TM.steps HC t (blankCfg S6.A) = some c :=
  runs_rename HC f2 rename2 (q := .C) (H18046.tree_ok (k := 2000000) (by simp [H18046.Good, H18046.wC]) H18046.reach_wC (by native_decide))

end Kin18046

#print axioms Kin18046.no_halt_long_C
