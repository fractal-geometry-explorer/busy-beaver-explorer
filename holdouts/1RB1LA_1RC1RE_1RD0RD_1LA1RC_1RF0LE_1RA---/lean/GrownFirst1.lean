import GrownFirstDefs

/-!
# The checks for GrownFirstRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem cf0_ok : cf0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cf2_ok : cf2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cf3_ok : cf3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cf1_ok : cf1.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

theorem first0_ok : (first0.ok && first0.fine && lf0.ok first0.v.C && first0.x.never) = true := more_step (by decide +kernel) cf0_ok

theorem first1_ok : (first1.ok && first1.fine && lf1.ok first1.v.C && first1.x.never) = true := more_step (by decide +kernel) cf0_ok

theorem first8_ok : (first8.ok && first8.fine && lf6.ok first8.v.C && first8.x.never) = true := more_step (by decide +kernel) cf0_ok

theorem first9_ok : (first9.ok && first9.fine && lf7.ok first9.v.C && first9.x.never) = true := more_step (by decide +kernel) cf0_ok

theorem first4_ok : (first4.ok && first4.fine && lf2.ok first4.v.C && first4.x.never) = true := more_step (by decide +kernel) cf2_ok

theorem first5_ok : (first5.ok && first5.fine && lf4.ok first5.v.C && first5.x.never) = true := more_step (by decide +kernel) cf2_ok

theorem first6_ok : (first6.ok && first6.fine && lf2.ok first6.v.C && first6.x.never) = true := more_step (by decide +kernel) cf3_ok

theorem first7_ok : (first7.ok && first7.fine && lf5.ok first7.v.C && first7.x.never) = true := more_step (by decide +kernel) cf3_ok

theorem first2_ok : (first2.ok && first2.fine && lf2.ok first2.v.C && first2.x.never) = true := more_step (by decide +kernel) cf1_ok

theorem first3_ok : (first3.ok && first3.fine && lf3.ok first3.v.C && first3.x.never) = true := more_step (by decide +kernel) cf1_ok

end H60438
