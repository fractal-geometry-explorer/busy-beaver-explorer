import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 13: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt0_ok : bt0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt2_ok : bt2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt0_ok)

private theorem bt34_ok : bt34.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem more2_ok : (more2.ok && more2.fine && kd2.ok more2.v.C && more2.x.never) = true := more_step (by decide +kernel) bt2_ok

theorem more3_ok : (more3.ok && more3.fine && kd3.ok more3.v.C && more3.x.never) = true := more_step (by decide +kernel) bt2_ok

theorem more46_ok : (more46.ok && more46.fine && kd31.ok more46.v.C && more46.x.never) = true := more_step (by decide +kernel) bt34_ok

theorem more47_ok : (more47.ok && more47.fine && kd32.ok more47.v.C && more47.x.never) = true := more_step (by decide +kernel) bt34_ok

end H60438
