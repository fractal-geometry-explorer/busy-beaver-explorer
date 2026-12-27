import ListBlank

/-! The long runs: no halt in the first 10^21 steps of the three holdouts with this table, by `ListRun.lean` with
`native_decide`.  Checked by `check_big.sh`, with compiled code loaded. -/

namespace H75094

open TM

theorem runsA_native : ∃ c, steps (10 ^ 21) init = some c :=
  runs_of start_A (n := 10 ^ 9) (m := 2100000) (by native_decide)
theorem runsB_native : ∃ c, TM.steps transB (10 ^ 21) (blankCfg .A) = some c :=
  runsB (runs_of start_B (n := 10 ^ 9) (m := 2100000) (by native_decide))
theorem runsD_native : ∃ c, TM.steps transD (10 ^ 21) (blankCfg .A) = some c :=
  runsD (runs_of start_D0 (n := 10 ^ 9) (m := 2100000) (by native_decide))

end H75094
