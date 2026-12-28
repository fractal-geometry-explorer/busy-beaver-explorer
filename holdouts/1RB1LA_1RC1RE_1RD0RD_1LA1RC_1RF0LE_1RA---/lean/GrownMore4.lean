import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 4: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt26_ok : bt26.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt27_ok : bt27.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt26_ok)

private theorem bt28_ok : bt28.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt26_ok)

theorem more32_ok : (more32.ok && more32.fine && kd19.ok more32.v.C && more32.x.never) = true := more_step (by decide +kernel) bt27_ok

theorem more33_ok : (more33.ok && more33.fine && kd20.ok more33.v.C && more33.x.never) = true := more_step (by decide +kernel) bt27_ok

theorem more34_ok : (more34.ok && more34.fine && kd21.ok more34.v.C && more34.x.never) = true := more_step (by decide +kernel) bt28_ok

theorem more35_ok : (more35.ok && more35.fine && kd22.ok more35.v.C && more35.x.never) = true := more_step (by decide +kernel) bt28_ok

end H60438
