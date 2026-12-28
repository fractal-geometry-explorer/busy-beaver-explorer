import Far

/-! The long run (`check_native.sh`; about 3 minutes with compiled code). -/

namespace H142609.Far

open TM

set_option maxHeartbeats 0 in
/-- **No halt in the first `10^151` steps.** -/
theorem no_halt : ∃ c, TM.steps trans (10 ^ 151) (blankCfg .A) = some c :=
  far_ok (e := 250) (by native_decide) (by decide +kernel)

end H142609.Far
