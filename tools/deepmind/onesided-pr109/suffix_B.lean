
/-! ## Halts-iff map (appended in busy-beaver-explorer, not part of DeepMind's file) -/

namespace BusyBeaver.@@NS@@

/-- **Halts-iff map.** `@@NAME@@` halts from the blank tape if and only if the orbit of DeepMind's start state
under their word-stack macro step `stepStack` reaches `none` (a state with no next macro step). -/
private theorem isHalt_iff_stack_orbit :
    BusyBeaver.IsHalt target ↔ ∃ j, BusyBeaver.iterGuardedStack (@@STEP_FN@@) j (@@S0@@) = none := by
  rw [target_eq_target_tm]
  exact isHalt_iff_stack_orbit_tm

#print axioms isHalt_iff_stack_orbit

end BusyBeaver.@@NS@@
