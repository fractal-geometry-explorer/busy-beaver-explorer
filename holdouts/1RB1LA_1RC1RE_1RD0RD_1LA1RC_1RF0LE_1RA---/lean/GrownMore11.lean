import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 11: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt27_ok : bt27.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt0_ok : bt0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt2_ok : bt2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt0_ok)

theorem more36_ok : (more36.ok && more36.fine && kd25.ok more36.v.C && more36.x.never) = true := more_step (by decide +kernel) bt27_ok

theorem more37_ok : (more37.ok && more37.fine && kd1.ok more37.v.C && more37.x.never) = true := more_step (by decide +kernel) bt27_ok

theorem more2_ok : (more2.ok && more2.fine && kd2.ok more2.v.C && more2.x.never) = true := more_step (by decide +kernel) bt2_ok

theorem more3_ok : (more3.ok && more3.fine && kd3.ok more3.v.C && more3.x.never) = true := more_step (by decide +kernel) bt2_ok

end H60438
