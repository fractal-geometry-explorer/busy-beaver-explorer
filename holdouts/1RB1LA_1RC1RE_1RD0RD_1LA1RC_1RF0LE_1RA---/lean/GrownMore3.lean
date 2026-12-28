import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 3: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt14_ok : bt14.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt15_ok : bt15.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt14_ok)

private theorem bt16_ok : bt16.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt15_ok)

private theorem bt17_ok : bt17.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt15_ok)

private theorem bt18_ok : bt18.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt14_ok)

private theorem bt19_ok : bt19.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt18_ok)

private theorem bt20_ok : bt20.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt18_ok)

theorem more18_ok : (more18.ok && more18.fine && kd12.ok more18.v.C && more18.x.never) = true := more_step (by decide +kernel) bt16_ok

theorem more19_ok : (more19.ok && more19.fine && kd13.ok more19.v.C && more19.x.never) = true := more_step (by decide +kernel) bt16_ok

theorem more20_ok : (more20.ok && more20.fine && kd14.ok more20.v.C && more20.x.never) = true := more_step (by decide +kernel) bt17_ok

theorem more21_ok : (more21.ok && more21.fine && kd1.ok more21.v.C && more21.x.never) = true := more_step (by decide +kernel) bt17_ok

theorem more22_ok : (more22.ok && more22.fine && kd12.ok more22.v.C && more22.x.never) = true := more_step (by decide +kernel) bt19_ok

theorem more23_ok : (more23.ok && more23.fine && kd13.ok more23.v.C && more23.x.never) = true := more_step (by decide +kernel) bt19_ok

theorem more24_ok : (more24.ok && more24.fine && kd14.ok more24.v.C && more24.x.never) = true := more_step (by decide +kernel) bt20_ok

theorem more25_ok : (more25.ok && more25.fine && kd1.ok more25.v.C && more25.x.never) = true := more_step (by decide +kernel) bt20_ok

end H60438
