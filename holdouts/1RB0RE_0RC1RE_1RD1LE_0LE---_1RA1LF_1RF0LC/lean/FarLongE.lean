import Far

/-! The long run of `Count.lean` for `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`: 175,083 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace Kin18046

open TM

/-- **No halt in the first 10^2000 steps** from blank tape. -/
theorem no_halt_long_180268 : ∀ t, t ≤ 10 ^ 2000 → ∃ c, TM.steps H180268 t (blankCfg S6.A) = some c :=
  runs_rename H180268 f1 rename1 (q := .E) (H18046.far_ok (k := 175083) H18046.reach_wE (by native_decide))

end Kin18046
