import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 3: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct2_ok : ct2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct3_ok : ct3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct2_ok)

theorem last2_ok : (last2.ok && last2.fine && ld2.ok last2.v.C && last2.x.never) = true := more_step (by decide +kernel) ct3_ok

theorem last3_ok : (last3.ok && last3.x.never) = true := calm_step (by decide +kernel) ct3_ok

end H60438
