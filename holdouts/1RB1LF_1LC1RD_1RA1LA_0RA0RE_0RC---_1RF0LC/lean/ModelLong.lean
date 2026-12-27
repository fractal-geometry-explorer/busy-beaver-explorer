import ModelFar

/-! The long run of `ModelFar.lean` for 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC: 3,000,000 steps of the integer model, about
nine minutes of compiled code (`check_model_long.sh`); not part of `check.sh`. -/

namespace H3292

/-- **No halt in the first 10^528,000 steps** of 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 528000 → ∃ c, steps t init = some c :=
  main_far (K := 3000000) (by native_decide)

end H3292
