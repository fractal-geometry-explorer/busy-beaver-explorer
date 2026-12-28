import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 6: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt33_ok : bt33.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt34_ok : bt34.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt33_ok)

private theorem bt35_ok : bt35.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt33_ok)

theorem more44_ok : (more44.ok && more44.fine && kd28.ok more44.v.C && more44.x.never) = true := more_step (by decide +kernel) bt34_ok

theorem more45_ok : (more45.ok && more45.fine && kd29.ok more45.v.C && more45.x.never) = true := more_step (by decide +kernel) bt34_ok

theorem more46_ok : (more46.ok && more46.fine && kd30.ok more46.v.C && more46.x.never) = true := more_step (by decide +kernel) bt35_ok

theorem more47_ok : (more47.ok && more47.fine && kd31.ok more47.v.C && more47.x.never) = true := more_step (by decide +kernel) bt35_ok

end H60438
