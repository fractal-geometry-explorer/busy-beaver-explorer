import GrownBetweenDefs

/-!
# The checks for GrownBetweenRuns.lean, part 2: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem cb13_ok : cb13.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb14_ok : cb14.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb13_ok)

private theorem cb15_ok : cb15.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb13_ok)

private theorem cb0_ok : cb0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb1_ok : cb1.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb0_ok)

private theorem cb2_ok : cb2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb0_ok)

private theorem cb10_ok : cb10.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb11_ok : cb11.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb10_ok)

private theorem cb12_ok : cb12.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb10_ok)

theorem betw16_ok : (betw16.ok && betw16.fine && lb9.ok betw16.v.C && betw16.x.never) = true := more_step (by decide +kernel) cb14_ok

theorem betw17_ok : (betw17.ok && betw17.x.never) = true := calm_step (by decide +kernel) cb14_ok

theorem betw18_ok : (betw18.ok && betw18.fine && lb10.ok betw18.v.C && betw18.x.never) = true := more_step (by decide +kernel) cb15_ok

theorem betw19_ok : (betw19.ok && betw19.x.never) = true := calm_step (by decide +kernel) cb15_ok

theorem betw0_ok : (betw0.ok && betw0.fine && lb0.ok betw0.v.C && betw0.x.never) = true := more_step (by decide +kernel) cb1_ok

theorem betw1_ok : (betw1.ok && betw1.fine && lb1.ok betw1.v.C && betw1.x.never) = true := more_step (by decide +kernel) cb1_ok

theorem betw2_ok : (betw2.ok && betw2.fine && lb2.ok betw2.v.C && betw2.x.never) = true := more_step (by decide +kernel) cb2_ok

theorem betw3_ok : (betw3.ok && betw3.fine && lb3.ok betw3.v.C && betw3.x.never) = true := more_step (by decide +kernel) cb2_ok

theorem betw12_ok : (betw12.ok && betw12.fine && lb7.ok betw12.v.C && betw12.x.never) = true := more_step (by decide +kernel) cb11_ok

theorem betw13_ok : (betw13.ok && betw13.fine && lb8.ok betw13.v.C && betw13.x.never) = true := more_step (by decide +kernel) cb11_ok

theorem betw14_ok : (betw14.ok && betw14.fine && lb7.ok betw14.v.C && betw14.x.never) = true := more_step (by decide +kernel) cb12_ok

theorem betw15_ok : (betw15.ok && betw15.fine && lb8.ok betw15.v.C && betw15.x.never) = true := more_step (by decide +kernel) cb12_ok

end H60438
