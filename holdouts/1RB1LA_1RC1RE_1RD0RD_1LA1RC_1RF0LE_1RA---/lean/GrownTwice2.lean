import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 2: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct0_ok : ct0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct1_ok : ct1.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct0_ok)

theorem last0_ok : (last0.ok && last0.fine && ld0.ok last0.v.C && last0.x.never) = true := more_step (by decide +kernel) ct1_ok

theorem last1_ok : (last1.ok && last1.fine && ld1.ok last1.v.e.C && last1.x.never) = true := twice_step (by decide +kernel) ct1_ok

end H60438
