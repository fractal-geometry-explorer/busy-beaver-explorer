import GrownTwiceDefs

/-!
# The checks for GrownTwiceRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem ct2_ok : ct2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem ct3_ok : ct3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct2_ok)

private theorem ct4_ok : ct4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct3_ok)

private theorem ct5_ok : ct5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct4_ok)

private theorem ct6_ok : ct6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct4_ok)

private theorem ct7_ok : ct7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct3_ok)

private theorem ct8_ok : ct8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct7_ok)

private theorem ct9_ok : ct9.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct7_ok)

private theorem ct10_ok : ct10.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct2_ok)

private theorem ct11_ok : ct11.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct10_ok)

private theorem ct12_ok : ct12.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct11_ok)

private theorem ct13_ok : ct13.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct11_ok)

private theorem ct14_ok : ct14.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct10_ok)

private theorem ct15_ok : ct15.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct14_ok)

private theorem ct16_ok : ct16.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact ct14_ok)

theorem last2_ok : (last2.ok && last2.fine && ld2.ok last2.v.C && last2.x.never) = true := more_step (by decide +kernel) ct5_ok

theorem last3_ok : (last3.ok && last3.fine && ld3.ok last3.v.C && last3.x.never) = true := more_step (by decide +kernel) ct5_ok

theorem last4_ok : (last4.ok && last4.fine && ld4.ok last4.v.C && last4.x.never) = true := more_step (by decide +kernel) ct6_ok

theorem last5_ok : (last5.ok && last5.fine && ld1.ok last5.v.e.C && last5.x.never) = true := twice_step (by decide +kernel) ct6_ok

theorem last6_ok : (last6.ok && last6.fine && ld2.ok last6.v.C && last6.x.never) = true := more_step (by decide +kernel) ct8_ok

theorem last7_ok : (last7.ok && last7.fine && ld3.ok last7.v.C && last7.x.never) = true := more_step (by decide +kernel) ct8_ok

theorem last8_ok : (last8.ok && last8.fine && ld4.ok last8.v.C && last8.x.never) = true := more_step (by decide +kernel) ct9_ok

theorem last9_ok : (last9.ok && last9.fine && ld1.ok last9.v.e.C && last9.x.never) = true := twice_step (by decide +kernel) ct9_ok

theorem last10_ok : (last10.ok && last10.fine && ld2.ok last10.v.C && last10.x.never) = true := more_step (by decide +kernel) ct12_ok

theorem last11_ok : (last11.ok && last11.fine && ld3.ok last11.v.C && last11.x.never) = true := more_step (by decide +kernel) ct12_ok

theorem last12_ok : (last12.ok && last12.fine && ld4.ok last12.v.C && last12.x.never) = true := more_step (by decide +kernel) ct13_ok

theorem last13_ok : (last13.ok && last13.fine && ld1.ok last13.v.e.C && last13.x.never) = true := twice_step (by decide +kernel) ct13_ok

theorem last14_ok : (last14.ok && last14.fine && ld2.ok last14.v.C && last14.x.never) = true := more_step (by decide +kernel) ct15_ok

theorem last15_ok : (last15.ok && last15.fine && ld3.ok last15.v.C && last15.x.never) = true := more_step (by decide +kernel) ct15_ok

theorem last16_ok : (last16.ok && last16.fine && ld4.ok last16.v.C && last16.x.never) = true := more_step (by decide +kernel) ct16_ok

theorem last17_ok : (last17.ok && last17.fine && ld1.ok last17.v.e.C && last17.x.never) = true := twice_step (by decide +kernel) ct16_ok

end H60438
