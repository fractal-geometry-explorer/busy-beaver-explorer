import GrownBetweenDefs

/-!
# The checks for GrownBetweenRuns.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

private theorem cb3_ok : cb3.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩)

private theorem cb4_ok : cb4.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb3_ok)

private theorem cb5_ok : cb5.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb4_ok)

private theorem cb6_ok : cb6.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb4_ok)

private theorem cb7_ok : cb7.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb3_ok)

private theorem cb8_ok : cb8.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb7_ok)

private theorem cb9_ok : cb9.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩; exact cb7_ok)

theorem betw4_ok : (betw4.ok && betw4.fine && lb4.ok betw4.v.C && betw4.x.never) = true := more_step (by decide +kernel) cb5_ok

theorem betw5_ok : (betw5.ok && betw5.fine && lb4.ok betw5.v.C && betw5.x.never) = true := more_step (by decide +kernel) cb5_ok

theorem betw6_ok : (betw6.ok && betw6.fine && lb5.ok betw6.v.C && betw6.x.never) = true := more_step (by decide +kernel) cb6_ok

theorem betw7_ok : (betw7.ok && betw7.fine && lb6.ok betw7.v.C && betw7.x.never) = true := more_step (by decide +kernel) cb6_ok

theorem betw8_ok : (betw8.ok && betw8.fine && lb4.ok betw8.v.C && betw8.x.never) = true := more_step (by decide +kernel) cb8_ok

theorem betw9_ok : (betw9.ok && betw9.fine && lb4.ok betw9.v.C && betw9.x.never) = true := more_step (by decide +kernel) cb8_ok

theorem betw10_ok : (betw10.ok && betw10.fine && lb5.ok betw10.v.C && betw10.x.never) = true := more_step (by decide +kernel) cb9_ok

theorem betw11_ok : (betw11.ok && betw11.fine && lb6.ok betw11.v.C && betw11.x.never) = true := more_step (by decide +kernel) cb9_ok

end H60438
