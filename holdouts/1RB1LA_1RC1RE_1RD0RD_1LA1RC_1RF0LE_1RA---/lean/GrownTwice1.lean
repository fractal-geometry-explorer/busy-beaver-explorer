import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct4_ok : ct4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct5_ok : ct5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct4_ok)

private theorem ct6_ok : ct6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct5_ok)

private theorem ct7_ok : ct7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct5_ok)

private theorem ct8_ok : ct8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct4_ok)

private theorem ct9_ok : ct9.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct8_ok)

private theorem ct10_ok : ct10.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct8_ok)

theorem last4_ok : (last4.ok && last4.fine && ld3.ok last4.v.C && last4.x.never) = true := more_step (by decide +kernel) ct6_ok

theorem last5_ok : (last5.ok && last5.fine && ld4.ok last5.v.C && last5.x.never) = true := more_step (by decide +kernel) ct6_ok

theorem last6_ok : (last6.ok && last6.fine && ld5.ok last6.v.C && last6.x.never) = true := more_step (by decide +kernel) ct7_ok

theorem last7_ok : (last7.ok && last7.fine && ld1.ok last7.v.e.C && last7.x.never) = true := twice_step (by decide +kernel) ct7_ok

theorem last8_ok : (last8.ok && last8.fine && ld3.ok last8.v.C && last8.x.never) = true := more_step (by decide +kernel) ct9_ok

theorem last9_ok : (last9.ok && last9.fine && ld4.ok last9.v.C && last9.x.never) = true := more_step (by decide +kernel) ct9_ok

theorem last10_ok : (last10.ok && last10.fine && ld5.ok last10.v.C && last10.x.never) = true := more_step (by decide +kernel) ct10_ok

theorem last11_ok : (last11.ok && last11.fine && ld1.ok last11.v.e.C && last11.x.never) = true := twice_step (by decide +kernel) ct10_ok

end H60438
