import Leg1
import Leg2
import Leg3
import Leg4
import Leg5
import Leg6
import Leg7
import Leg8
import Leg9

/-!
# No halt within 1,115,995,988,860 steps

Written by `py/legs.py`.  9 legs of 8,000,000,000 moves of the block machine (`Replay.lean`); each leg is evaluated by compiled code
(`native_decide`), that the block machine is the Turing machine is proved by the kernel.
-/

namespace H124869

open TM

theorem leg_steps {n t : Nat} {x y : X} (h : run n x 0 = (true, y, t)) : steps t x.cfg = some y.cfg := (run_sound n h).2

/-- After 1,115,995,988,860 steps from blank tape the machine is still running. -/
theorem blank_runs_long : ∃ c, steps 1115995988860 init = some c :=
  ⟨x9.cfg, steps_congr trans (by decide) (steps_seq trans start_cfg (steps_seq trans (leg_steps leg1) (steps_seq trans (leg_steps leg2) (steps_seq trans (leg_steps leg3) (steps_seq trans (leg_steps leg4) (steps_seq trans (leg_steps leg5) (steps_seq trans (leg_steps leg6) (steps_seq trans (leg_steps leg7) (steps_seq trans (leg_steps leg8) (leg_steps leg9))))))))))⟩

#print axioms blank_runs_long

end H124869
