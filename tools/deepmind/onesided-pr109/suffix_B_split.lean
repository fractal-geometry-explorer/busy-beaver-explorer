
/-! ## Halts-iff map, second half (appended in busy-beaver-explorer, not part of DeepMind's file)

`Proof.lean` (appended there) proves `isHalt_iff_stack_orbit_tm : IsHalt target_tm ↔ ∃ j, iterGuardedStack
@@STEP_FN@@ j @@S0@@ = none`; this file's `target_eq_target_tm` identifies `target_tm` with the loaded table. -/

namespace BusyBeaver.@@NS@@

private theorem isHalt_target_iff_tm : BusyBeaver.IsHalt target ↔ BusyBeaver.IsHalt target_tm := by
  rw [target_eq_target_tm]

#print axioms isHalt_target_iff_tm

end BusyBeaver.@@NS@@
