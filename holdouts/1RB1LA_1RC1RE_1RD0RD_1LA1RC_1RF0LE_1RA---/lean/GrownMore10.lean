import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 10: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt17_ok : bt17.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt18_ok : bt18.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt17_ok)

theorem more22_ok : (more22.ok && more22.fine && kd9.ok more22.v.C && more22.x.never) = true := more_step (by decide +kernel) bt18_ok

theorem more23_ok : (more23.ok && more23.fine && kd16.ok more23.v.C && more23.x.never) = true := more_step (by decide +kernel) bt18_ok

end H60438
