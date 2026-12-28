import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 2: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt19_ok : bt19.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt20_ok : bt20.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt19_ok)

private theorem bt21_ok : bt21.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt20_ok)

private theorem bt22_ok : bt22.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt20_ok)

private theorem bt23_ok : bt23.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt19_ok)

private theorem bt24_ok : bt24.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt23_ok)

private theorem bt25_ok : bt25.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt23_ok)

theorem more24_ok : (more24.ok && more24.fine && kd17.ok more24.v.C && more24.x.never) = true := more_step (by decide +kernel) bt21_ok

theorem more25_ok : (more25.ok && more25.fine && kd18.ok more25.v.C && more25.x.never) = true := more_step (by decide +kernel) bt21_ok

theorem more26_ok : (more26.ok && more26.fine && kd17.ok more26.v.C && more26.x.never) = true := more_step (by decide +kernel) bt22_ok

theorem more27_ok : (more27.ok && more27.fine && kd18.ok more27.v.C && more27.x.never) = true := more_step (by decide +kernel) bt22_ok

theorem more28_ok : (more28.ok && more28.fine && kd17.ok more28.v.C && more28.x.never) = true := more_step (by decide +kernel) bt24_ok

theorem more29_ok : (more29.ok && more29.fine && kd18.ok more29.v.C && more29.x.never) = true := more_step (by decide +kernel) bt24_ok

theorem more30_ok : (more30.ok && more30.fine && kd17.ok more30.v.C && more30.x.never) = true := more_step (by decide +kernel) bt25_ok

theorem more31_ok : (more31.ok && more31.fine && kd18.ok more31.v.C && more31.x.never) = true := more_step (by decide +kernel) bt25_ok

end H60438
