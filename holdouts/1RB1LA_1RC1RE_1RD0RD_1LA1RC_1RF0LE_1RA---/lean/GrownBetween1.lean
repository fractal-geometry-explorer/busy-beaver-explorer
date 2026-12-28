import GrownBetweenDefs

/-!
# The checks for GrownBetweenRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem cb0_ok : cb0.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb1_ok : cb1.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb0_ok)

private theorem cb2_ok : cb2.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb0_ok)

private theorem cb3_ok : cb3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb4_ok : cb4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb3_ok)

private theorem cb5_ok : cb5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb3_ok)

private theorem cb6_ok : cb6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb7_ok : cb7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb6_ok)

private theorem cb8_ok : cb8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb6_ok)

theorem betw0_ok : (betw0.ok && betw0.fine && lb0.ok betw0.v.C && betw0.x.never) = true := more_step (by decide +kernel) cb1_ok

theorem betw1_ok : (betw1.ok && betw1.x.never) = true := calm_step (by decide +kernel) cb1_ok

theorem betw2_ok : (betw2.ok && betw2.fine && lb1.ok betw2.v.C && betw2.x.never) = true := more_step (by decide +kernel) cb2_ok

theorem betw3_ok : (betw3.ok && betw3.x.never) = true := calm_step (by decide +kernel) cb2_ok

theorem betw4_ok : (betw4.ok && betw4.fine && lb2.ok betw4.v.C && betw4.x.never) = true := more_step (by decide +kernel) cb4_ok

theorem betw5_ok : (betw5.ok && betw5.fine && lb3.ok betw5.v.C && betw5.x.never) = true := more_step (by decide +kernel) cb4_ok

theorem betw6_ok : (betw6.ok && betw6.fine && lb4.ok betw6.v.C && betw6.x.never) = true := more_step (by decide +kernel) cb5_ok

theorem betw7_ok : (betw7.ok && betw7.fine && lb5.ok betw7.v.C && betw7.x.never) = true := more_step (by decide +kernel) cb5_ok

theorem betw8_ok : (betw8.ok && betw8.fine && lb6.ok betw8.v.C && betw8.x.never) = true := more_step (by decide +kernel) cb7_ok

theorem betw9_ok : (betw9.ok && betw9.fine && lb7.ok betw9.v.C && betw9.x.never) = true := more_step (by decide +kernel) cb7_ok

theorem betw10_ok : (betw10.ok && betw10.fine && lb6.ok betw10.v.C && betw10.x.never) = true := more_step (by decide +kernel) cb8_ok

theorem betw11_ok : (betw11.ok && betw11.fine && lb7.ok betw11.v.C && betw11.x.never) = true := more_step (by decide +kernel) cb8_ok

end H60438
