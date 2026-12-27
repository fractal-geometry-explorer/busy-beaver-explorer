import ModelFar

/-! The long run of `ModelFar.lean` for 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---: 3,000,000 steps of the integer model, about
nine minutes of compiled code (`check_model_long.sh`); not part of `check.sh`. -/

namespace H22465

/-- **No halt in the first 10^528,000 steps** of 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB--- from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 528000 → ∃ c, TM.steps H22465.trans t (TM.blankCfg .A) = some c :=
  H22465.far (K := 3000000) (by native_decide)

end H22465
