import ModelFar

/-! The long run of `ModelFar.lean` for 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---: 3,000,000 steps of the integer model, about
nine minutes of compiled code (`check_model_long.sh`); not part of `check.sh`. -/

namespace H126070

/-- **No halt in the first 10^528,000 steps** of 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA--- from blank tape. -/
theorem no_halt_long : ∀ t, t ≤ 10 ^ 528000 → ∃ c, TM.steps H126070.trans t (TM.blankCfg .A) = some c :=
  H126070.far (K := 3000000) (by native_decide)

end H126070
