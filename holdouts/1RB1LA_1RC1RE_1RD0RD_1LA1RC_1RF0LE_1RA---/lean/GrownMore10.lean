import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 10: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt4_ok : bt4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt5_ok : bt5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt4_ok)

private theorem bt6_ok : bt6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt4_ok)

private theorem bt0_ok : bt0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem more6_ok : (more6.ok && more6.fine && kd6.ok more6.v.C && more6.x.never) = true := more_step (by decide +kernel) bt5_ok

theorem more7_ok : (more7.ok && more7.fine && kd7.ok more7.v.C && more7.x.never) = true := more_step (by decide +kernel) bt5_ok

theorem more8_ok : (more8.ok && more8.fine && kd8.ok more8.v.C && more8.x.never) = true := more_step (by decide +kernel) bt6_ok

theorem more9_ok : (more9.ok && more9.fine && kd9.ok more9.v.C && more9.x.never) = true := more_step (by decide +kernel) bt6_ok

theorem more26_ok : (more26.ok && more26.fine && kd15.ok more26.v.C && more26.x.never) = true := more_step (by decide +kernel) bt0_ok

theorem more27_ok : (more27.ok && more27.fine && kd16.ok more27.v.C && more27.x.never) = true := more_step (by decide +kernel) bt0_ok

end H60438
