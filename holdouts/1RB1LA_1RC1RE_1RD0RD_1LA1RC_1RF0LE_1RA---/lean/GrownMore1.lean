import GrownMoreDefs

/-!
# The checks for GrownMoreRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem bt35_ok : bt35.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem bt36_ok : bt36.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt35_ok)

private theorem bt37_ok : bt37.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt36_ok)

private theorem bt38_ok : bt38.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt37_ok)

private theorem bt39_ok : bt39.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt37_ok)

private theorem bt40_ok : bt40.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt36_ok)

private theorem bt41_ok : bt41.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt40_ok)

private theorem bt42_ok : bt42.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt40_ok)

private theorem bt43_ok : bt43.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt35_ok)

private theorem bt44_ok : bt44.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt43_ok)

private theorem bt45_ok : bt45.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt44_ok)

private theorem bt46_ok : bt46.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt44_ok)

private theorem bt47_ok : bt47.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt43_ok)

private theorem bt48_ok : bt48.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt47_ok)

private theorem bt49_ok : bt49.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact bt47_ok)

theorem more48_ok : (more48.ok && more48.fine && kd33.ok more48.v.C && more48.x.never) = true := more_step (by decide +kernel) bt38_ok

theorem more49_ok : (more49.ok && more49.fine && kd34.ok more49.v.C && more49.x.never) = true := more_step (by decide +kernel) bt38_ok

theorem more50_ok : (more50.ok && more50.fine && kd35.ok more50.v.C && more50.x.never) = true := more_step (by decide +kernel) bt39_ok

theorem more51_ok : (more51.ok && more51.fine && kd36.ok more51.v.C && more51.x.never) = true := more_step (by decide +kernel) bt39_ok

theorem more52_ok : (more52.ok && more52.fine && kd37.ok more52.v.C && more52.x.never) = true := more_step (by decide +kernel) bt41_ok

theorem more53_ok : (more53.ok && more53.fine && kd38.ok more53.v.C && more53.x.never) = true := more_step (by decide +kernel) bt41_ok

theorem more54_ok : (more54.ok && more54.fine && kd39.ok more54.v.C && more54.x.never) = true := more_step (by decide +kernel) bt42_ok

theorem more55_ok : (more55.ok && more55.fine && kd40.ok more55.v.C && more55.x.never) = true := more_step (by decide +kernel) bt42_ok

theorem more56_ok : (more56.ok && more56.fine && kd41.ok more56.v.C && more56.x.never) = true := more_step (by decide +kernel) bt45_ok

theorem more57_ok : (more57.ok && more57.fine && kd9.ok more57.v.C && more57.x.never) = true := more_step (by decide +kernel) bt45_ok

theorem more58_ok : (more58.ok && more58.fine && kd42.ok more58.v.C && more58.x.never) = true := more_step (by decide +kernel) bt46_ok

theorem more59_ok : (more59.ok && more59.fine && kd43.ok more59.v.C && more59.x.never) = true := more_step (by decide +kernel) bt46_ok

theorem more60_ok : (more60.ok && more60.fine && kd40.ok more60.v.C && more60.x.never) = true := more_step (by decide +kernel) bt48_ok

theorem more61_ok : (more61.ok && more61.fine && kd9.ok more61.v.C && more61.x.never) = true := more_step (by decide +kernel) bt48_ok

theorem more62_ok : (more62.ok && more62.fine && kd44.ok more62.v.C && more62.x.never) = true := more_step (by decide +kernel) bt49_ok

theorem more63_ok : (more63.ok && more63.fine && kd45.ok more63.v.C && more63.x.never) = true := more_step (by decide +kernel) bt49_ok

end H60438
