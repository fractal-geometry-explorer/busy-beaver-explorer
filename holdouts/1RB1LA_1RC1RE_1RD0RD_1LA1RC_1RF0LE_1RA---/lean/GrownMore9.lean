import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 9: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt37_ok : bt37.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt38_ok : bt38.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt37_ok)

private theorem bt39_ok : bt39.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt37_ok)

theorem more50_ok : (more50.ok && more50.fine && kd1.ok more50.v.C && more50.x.never) = true := more_step (by decide +kernel) bt38_ok

theorem more51_ok : (more51.ok && more51.fine && kd34.ok more51.v.C && more51.x.never) = true := more_step (by decide +kernel) bt38_ok

theorem more52_ok : (more52.ok && more52.fine && kd35.ok more52.v.C && more52.x.never) = true := more_step (by decide +kernel) bt39_ok

theorem more53_ok : (more53.ok && more53.fine && kd36.ok more53.v.C && more53.x.never) = true := more_step (by decide +kernel) bt39_ok

end H60438
