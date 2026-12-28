import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 7: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt14_ok : bt14.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt15_ok : bt15.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt14_ok)

private theorem bt16_ok : bt16.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt14_ok)

theorem more18_ok : (more18.ok && more18.fine && kd13.ok more18.v.C && more18.x.never) = true := more_step (by decide +kernel) bt15_ok

theorem more19_ok : (more19.ok && more19.fine && kd5.ok more19.v.C && more19.x.never) = true := more_step (by decide +kernel) bt15_ok

theorem more20_ok : (more20.ok && more20.fine && kd14.ok more20.v.C && more20.x.never) = true := more_step (by decide +kernel) bt16_ok

theorem more21_ok : (more21.ok && more21.fine && kd15.ok more21.v.C && more21.x.never) = true := more_step (by decide +kernel) bt16_ok

theorem more38_ok : (more38.ok && more38.fine && kd25.ok more38.v.C && more38.x.never) = true := more_step (by decide +kernel) bt14_ok

theorem more39_ok : (more39.ok && more39.fine && kd26.ok more39.v.C && more39.x.never) = true := more_step (by decide +kernel) bt14_ok

end H60438
