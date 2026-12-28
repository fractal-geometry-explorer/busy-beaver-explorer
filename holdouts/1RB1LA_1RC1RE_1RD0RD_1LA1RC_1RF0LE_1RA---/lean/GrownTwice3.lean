import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 3: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct17_ok : ct17.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct18_ok : ct18.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct17_ok)

theorem last18_ok : (last18.ok && last18.fine && ld5.ok last18.v.C && last18.x.never) = true := more_step (by decide +kernel) ct18_ok

theorem last19_ok : (last19.ok && last19.x.never) = true := calm_step (by decide +kernel) ct18_ok

end H60438
