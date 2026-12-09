import Pass

/-! # From blank tape into the wall model, and 104 passes of it

Written by `py/reach.py 178 104`.  The first 77400 steps are run by the list simulator of `tools/lean/TM/Fin.lean`
(evaluated by the kernel); they end at a record configuration of the wall model.  Then `passN_spec` gives 104
passes of the model (`mpass`, evaluated by the kernel), 106204 more steps: in all 183604 steps from blank tape, with
no halt, to a record configuration with 3 walls.
-/

namespace H66058

open TM

/-- Blank tape reaches the record `Λ = 111101111`-type configuration of the model after 77400 steps. -/
theorem reach_start : steps 77400 init = some (record 2 12 [(1, 30), (4, 9), (1, 13)]) := by
  rw [record_eq]
  exact blank_reaches trans (by decide +kernel)

set_option maxRecDepth 200000 in
/-- 104 passes of the wall model. -/
theorem reach_passes : steps 106204 (record 2 12 [(1, 30), (4, 9), (1, 13)]) = some (record 1 74 [(5, 7), (5, 3), (0, 10)]) :=
  passN_spec 104 2 12 [(1, 30), (4, 9), (1, 13)] 1 74 [(5, 7), (5, 3), (0, 10)] 106204 (by decide +kernel)

/-- From blank tape: 183604 steps without a halt, ending at a record of the model. -/
theorem reach_total : steps 183604 init = some (record 1 74 [(5, 7), (5, 3), (0, 10)]) :=
  steps_congr trans (a := 77400 + 106204) (by decide) (steps_seq trans reach_start reach_passes)

end H66058
