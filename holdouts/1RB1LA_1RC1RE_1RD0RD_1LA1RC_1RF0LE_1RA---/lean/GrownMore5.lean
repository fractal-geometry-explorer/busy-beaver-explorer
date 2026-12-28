import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 5: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt50_ok : bt50.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt51_ok : bt51.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt50_ok)

private theorem bt52_ok : bt52.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt50_ok)

theorem more66_ok : (more66.ok && more66.fine && kd45.ok more66.v.C && more66.x.never) = true := more_step (by decide +kernel) bt51_ok

theorem more67_ok : (more67.ok && more67.fine && kd46.ok more67.v.C && more67.x.never) = true := more_step (by decide +kernel) bt51_ok

theorem more68_ok : (more68.ok && more68.fine && kd47.ok more68.v.C && more68.x.never) = true := more_step (by decide +kernel) bt52_ok

theorem more69_ok : (more69.ok && more69.fine && kd17.ok more69.v.C && more69.x.never) = true := more_step (by decide +kernel) bt52_ok

end H60438
