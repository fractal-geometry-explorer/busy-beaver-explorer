import Frame

/-!
# 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF: the first 156,314 steps of the token map

`orbit_runs` : the orbit of `start` under `next` does not stop in its first 156,314 steps, evaluated by the kernel
(`rfl`, no `native_decide`).  With `halts_iff` this is a kernel proof that the run from blank tape does not halt while
the token map makes these steps.  By the step counts of `Macro.lean` (summed in `py/frame.py`, not in Lean) they are
the first 1,000,009 machine steps.
-/

namespace H139327

open TM

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem orbit_runs : (orbit next start 156314).isSome = true := by rfl

end H139327
