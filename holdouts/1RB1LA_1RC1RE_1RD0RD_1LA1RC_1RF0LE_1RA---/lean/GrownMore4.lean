import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 4: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt28_ok : bt28.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt29_ok : bt29.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt28_ok)

private theorem bt30_ok : bt30.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt28_ok)

theorem more38_ok : (more38.ok && more38.fine && kd4.ok more38.v.C && more38.x.never) = true := more_step (by decide +kernel) bt29_ok

theorem more39_ok : (more39.ok && more39.fine && kd1.ok more39.v.C && more39.x.never) = true := more_step (by decide +kernel) bt29_ok

theorem more40_ok : (more40.ok && more40.fine && kd0.ok more40.v.C && more40.x.never) = true := more_step (by decide +kernel) bt30_ok

theorem more41_ok : (more41.ok && more41.fine && kd26.ok more41.v.C && more41.x.never) = true := more_step (by decide +kernel) bt30_ok

end H60438
