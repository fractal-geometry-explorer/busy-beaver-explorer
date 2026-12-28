import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 12: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt31_ok : bt31.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt32_ok : bt32.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt31_ok)

private theorem bt0_ok : bt0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt1_ok : bt1.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt0_ok)

theorem more42_ok : (more42.ok && more42.fine && kd6.ok more42.v.C && more42.x.never) = true := more_step (by decide +kernel) bt32_ok

theorem more43_ok : (more43.ok && more43.fine && kd27.ok more43.v.C && more43.x.never) = true := more_step (by decide +kernel) bt32_ok

theorem more0_ok : (more0.ok && more0.fine && kd0.ok more0.v.C && more0.x.never) = true := more_step (by decide +kernel) bt1_ok

theorem more1_ok : (more1.ok && more1.fine && kd1.ok more1.v.C && more1.x.never) = true := more_step (by decide +kernel) bt1_ok

end H60438
