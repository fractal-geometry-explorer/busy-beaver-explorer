import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 14: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt40_ok : bt40.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt41_ok : bt41.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt40_ok)

private theorem bt36_ok : bt36.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem more54_ok : (more54.ok && more54.fine && kd15.ok more54.v.C && more54.x.never) = true := more_step (by decide +kernel) bt41_ok

theorem more55_ok : (more55.ok && more55.fine && kd37.ok more55.v.C && more55.x.never) = true := more_step (by decide +kernel) bt41_ok

theorem more48_ok : (more48.ok && more48.fine && kd32.ok more48.v.C && more48.x.never) = true := more_step (by decide +kernel) bt36_ok

theorem more49_ok : (more49.ok && more49.fine && kd33.ok more49.v.C && more49.x.never) = true := more_step (by decide +kernel) bt36_ok

end H60438
