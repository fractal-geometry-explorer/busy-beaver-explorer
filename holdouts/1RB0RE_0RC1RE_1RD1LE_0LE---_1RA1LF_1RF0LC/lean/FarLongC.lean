import Far

/-! The long run of `Count.lean` for `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`: 176,023 moves, about seven minutes of compiled code
(`check_far_long.sh`); not part of `check.sh`. -/

namespace Kin18046

open TM

/-- **No halt in the first 10^2000 steps** from blank tape. -/
theorem no_halt_long_C : ∀ t, t ≤ 10 ^ 2000 → ∃ c, TM.steps HC t (blankCfg S6.A) = some c :=
  runs_rename HC f2 rename2 (q := .C) (H18046.far_ok (k := 176023) H18046.reach_wC (by native_decide))

end Kin18046
