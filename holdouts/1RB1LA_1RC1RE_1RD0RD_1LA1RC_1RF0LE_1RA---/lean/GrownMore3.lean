import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 3: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt4_ok : bt4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt5_ok : bt5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt4_ok)

private theorem bt6_ok : bt6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt5_ok)

private theorem bt7_ok : bt7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt5_ok)

private theorem bt8_ok : bt8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt4_ok)

private theorem bt9_ok : bt9.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt8_ok)

private theorem bt10_ok : bt10.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt8_ok)

theorem more6_ok : (more6.ok && more6.fine && kd6.ok more6.v.C && more6.x.never) = true := more_step (by decide +kernel) bt6_ok

theorem more7_ok : (more7.ok && more7.fine && kd7.ok more7.v.C && more7.x.never) = true := more_step (by decide +kernel) bt6_ok

theorem more8_ok : (more8.ok && more8.fine && kd8.ok more8.v.C && more8.x.never) = true := more_step (by decide +kernel) bt7_ok

theorem more9_ok : (more9.ok && more9.fine && kd5.ok more9.v.C && more9.x.never) = true := more_step (by decide +kernel) bt7_ok

theorem more10_ok : (more10.ok && more10.fine && kd6.ok more10.v.C && more10.x.never) = true := more_step (by decide +kernel) bt9_ok

theorem more11_ok : (more11.ok && more11.fine && kd7.ok more11.v.C && more11.x.never) = true := more_step (by decide +kernel) bt9_ok

theorem more12_ok : (more12.ok && more12.fine && kd8.ok more12.v.C && more12.x.never) = true := more_step (by decide +kernel) bt10_ok

theorem more13_ok : (more13.ok && more13.fine && kd5.ok more13.v.C && more13.x.never) = true := more_step (by decide +kernel) bt10_ok

end H60438
