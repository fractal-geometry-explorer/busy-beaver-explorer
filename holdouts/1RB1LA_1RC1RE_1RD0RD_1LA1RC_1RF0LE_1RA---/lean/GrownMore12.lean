import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 12: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt53_ok : bt53.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt54_ok : bt54.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt53_ok)

theorem more68_ok : (more68.ok && more68.fine && kd25.ok more68.v.C && more68.x.never) = true := more_step (by decide +kernel) bt54_ok

theorem more69_ok : (more69.ok && more69.fine && kd50.ok more69.v.C && more69.x.never) = true := more_step (by decide +kernel) bt54_ok

end H60438
