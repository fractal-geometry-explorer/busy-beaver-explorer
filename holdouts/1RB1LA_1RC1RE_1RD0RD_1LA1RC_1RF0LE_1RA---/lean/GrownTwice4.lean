import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 4: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct12_ok : ct12.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct11_ok : ct11.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem last14_ok : (last14.ok && last14.fine && ld8.ok last14.v.e.C && last14.x.never) = true := twice_step (by decide +kernel) ct12_ok

theorem last15_ok : (last15.ok && last15.fine && ld9.ok last15.v.C && last15.x.never) = true := more_step (by decide +kernel) ct12_ok

theorem last12_ok : (last12.ok && last12.fine && ld6.ok last12.v.e.C && last12.x.never) = true := twice_step (by decide +kernel) ct11_ok

theorem last13_ok : (last13.ok && last13.fine && ld7.ok last13.v.e.C && last13.x.never) = true := twice_step (by decide +kernel) ct11_ok

end H60438
