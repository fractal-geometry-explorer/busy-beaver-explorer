import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 7: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt21_ok : bt21.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt22_ok : bt22.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt21_ok)

private theorem bt23_ok : bt23.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt21_ok)

theorem more28_ok : (more28.ok && more28.fine && kd17.ok more28.v.C && more28.x.never) = true := more_step (by decide +kernel) bt22_ok

theorem more29_ok : (more29.ok && more29.fine && kd18.ok more29.v.C && more29.x.never) = true := more_step (by decide +kernel) bt22_ok

theorem more30_ok : (more30.ok && more30.fine && kd19.ok more30.v.C && more30.x.never) = true := more_step (by decide +kernel) bt23_ok

theorem more31_ok : (more31.ok && more31.fine && kd20.ok more31.v.C && more31.x.never) = true := more_step (by decide +kernel) bt23_ok

end H60438
