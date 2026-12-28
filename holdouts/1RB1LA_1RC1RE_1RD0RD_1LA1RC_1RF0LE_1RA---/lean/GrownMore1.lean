import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt43_ok : bt43.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt44_ok : bt44.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt43_ok)

private theorem bt45_ok : bt45.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt44_ok)

private theorem bt46_ok : bt46.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt44_ok)

private theorem bt47_ok : bt47.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt43_ok)

private theorem bt48_ok : bt48.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt47_ok)

private theorem bt49_ok : bt49.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt47_ok)

theorem more58_ok : (more58.ok && more58.fine && kd39.ok more58.v.C && more58.x.never) = true := more_step (by decide +kernel) bt45_ok

theorem more59_ok : (more59.ok && more59.fine && kd6.ok more59.v.C && more59.x.never) = true := more_step (by decide +kernel) bt45_ok

theorem more60_ok : (more60.ok && more60.fine && kd40.ok more60.v.C && more60.x.never) = true := more_step (by decide +kernel) bt46_ok

theorem more61_ok : (more61.ok && more61.fine && kd41.ok more61.v.C && more61.x.never) = true := more_step (by decide +kernel) bt46_ok

theorem more62_ok : (more62.ok && more62.fine && kd42.ok more62.v.C && more62.x.never) = true := more_step (by decide +kernel) bt48_ok

theorem more63_ok : (more63.ok && more63.fine && kd6.ok more63.v.C && more63.x.never) = true := more_step (by decide +kernel) bt48_ok

theorem more64_ok : (more64.ok && more64.fine && kd43.ok more64.v.C && more64.x.never) = true := more_step (by decide +kernel) bt49_ok

theorem more65_ok : (more65.ok && more65.fine && kd44.ok more65.v.C && more65.x.never) = true := more_step (by decide +kernel) bt49_ok

end H60438
