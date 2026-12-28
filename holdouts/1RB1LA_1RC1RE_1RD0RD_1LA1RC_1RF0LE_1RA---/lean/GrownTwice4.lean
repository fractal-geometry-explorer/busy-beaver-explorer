import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 4: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct20_ok : ct20.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct19_ok : ct19.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem last22_ok : (last22.ok && last22.fine && ld8.ok last22.v.e.C && last22.x.never) = true := twice_step (by decide +kernel) ct20_ok

theorem last23_ok : (last23.ok && last23.fine && ld9.ok last23.v.C && last23.x.never) = true := more_step (by decide +kernel) ct20_ok

theorem last20_ok : (last20.ok && last20.fine && ld6.ok last20.v.e.C && last20.x.never) = true := twice_step (by decide +kernel) ct19_ok

theorem last21_ok : (last21.ok && last21.fine && ld7.ok last21.v.e.C && last21.x.never) = true := twice_step (by decide +kernel) ct19_ok

end H60438
