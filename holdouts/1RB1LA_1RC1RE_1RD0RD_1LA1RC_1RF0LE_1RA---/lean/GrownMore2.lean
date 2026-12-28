import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 2: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt7_ok : bt7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt8_ok : bt8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt7_ok)

private theorem bt9_ok : bt9.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt8_ok)

private theorem bt10_ok : bt10.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt8_ok)

private theorem bt11_ok : bt11.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt7_ok)

private theorem bt12_ok : bt12.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt11_ok)

private theorem bt13_ok : bt13.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt11_ok)

theorem more10_ok : (more10.ok && more10.fine && kd10.ok more10.v.C && more10.x.never) = true := more_step (by decide +kernel) bt9_ok

theorem more11_ok : (more11.ok && more11.fine && kd11.ok more11.v.C && more11.x.never) = true := more_step (by decide +kernel) bt9_ok

theorem more12_ok : (more12.ok && more12.fine && kd10.ok more12.v.C && more12.x.never) = true := more_step (by decide +kernel) bt10_ok

theorem more13_ok : (more13.ok && more13.fine && kd11.ok more13.v.C && more13.x.never) = true := more_step (by decide +kernel) bt10_ok

theorem more14_ok : (more14.ok && more14.fine && kd10.ok more14.v.C && more14.x.never) = true := more_step (by decide +kernel) bt12_ok

theorem more15_ok : (more15.ok && more15.fine && kd11.ok more15.v.C && more15.x.never) = true := more_step (by decide +kernel) bt12_ok

theorem more16_ok : (more16.ok && more16.fine && kd10.ok more16.v.C && more16.x.never) = true := more_step (by decide +kernel) bt13_ok

theorem more17_ok : (more17.ok && more17.fine && kd11.ok more17.v.C && more17.x.never) = true := more_step (by decide +kernel) bt13_ok

end H60438
