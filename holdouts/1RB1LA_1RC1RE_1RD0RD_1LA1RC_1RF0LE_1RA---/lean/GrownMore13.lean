import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 13: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt42_ok : bt42.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt3_ok : bt3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem more56_ok : (more56.ok && more56.fine && kd38.ok more56.v.C && more56.x.never) = true := more_step (by decide +kernel) bt42_ok

theorem more57_ok : (more57.ok && more57.fine && kd1.ok more57.v.C && more57.x.never) = true := more_step (by decide +kernel) bt42_ok

theorem more4_ok : (more4.ok && more4.fine && kd4.ok more4.v.C && more4.x.never) = true := more_step (by decide +kernel) bt3_ok

theorem more5_ok : (more5.ok && more5.fine && kd5.ok more5.v.C && more5.x.never) = true := more_step (by decide +kernel) bt3_ok

end H60438
