import Final
import OrbitCore

/-!
# 1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA as an explicit node map

`OrbitCore.lean` (the same file as in `holdouts/1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/lean`, namespace changed)
turns the replay certificate into a function on nodes `(class, counts)`; here it is applied to the 7,030 classes of
the mirror run (`MachineM.lean`: the table of 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD started in D).  The run
reaches the node `(0, [21])`, the mirrored tape `F> 00001101 (1000)^21 10111010110100001`, and from there:

* `H163738.halts_iff_orbit`: 1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA halts from blank tape if and only if the
  orbit of `(0, [21])` under `nextN cls` meets class 6285, the halting shape `F> 00001101 (1000)^P
  101110110100001101` (P odd, P ≥ 21), the only class with `isH` set.
* `no_halt_1e7`: the first 10^7 nodes of that orbit are defined and none is in class 6285
  (`reach_node_1e7`: the mirror run reaches its 10^7-th node).  This certificate has no cycle rules, so a node is
  a small step of the block-count process (counts of 5 to 6 digits there).

Trust: the soundness of the map and the mirror are checked by the kernel; `cls_ok` (the certificate) and the scan
are `native_decide` evaluations.
-/

namespace H163738M

open TM

theorem x0_props : NOk cls (0, [21]) ∧ isHN cls (0, [21]) = false ∧ Reach init (ncfg cls (0, [21])) :=
  arrives_node T_ok arrive_ok

/-- Class 6285 is the only halting class. -/
theorem onlyH_6285 : onlyH cls 6285 = true := by native_decide

theorem isHN_iff (x : Node) : isHN cls x = true ↔ x.1 = 6285 :=
  isHN_iff_of_onlyH onlyH_6285 (by rw [cls_length]; decide) x

/-- The mirror run (the table started in D) halts if and only if the orbit meets class 6285. -/
theorem halts_iff_orbit : HaltsFromBlank ↔ ∃ k x, orbit cls (0, [21]) k = some x ∧ x.1 = 6285 := by
  rw [halts_iff_orbit_of_checks T_ok cls_ok x0_props.1 x0_props.2.2]
  simp only [isHN_iff]

theorem scan_1e7 : scan cls (0, [21]) 10000000 = true := by native_decide

theorem no_halt_1e7 : ∀ k < 10000000, ∀ x, orbit cls (0, [21]) k = some x → x.1 ≠ 6285 := by
  intro k hk x hx
  have := (scan_sound cls 10000000 (0, [21]) scan_1e7).2 k hk x hx
  intro e
  rw [(isHN_iff x).2 e] at this
  cases this

/-- The mirror run reaches the 10^7-th node of the orbit (so it does not halt before). -/
theorem reach_node_1e7 : ∃ x, orbit cls (0, [21]) 10000000 = some x ∧ Reach init (ncfg cls x) := by
  obtain ⟨x, hx⟩ := (scan_sound cls 10000000 (0, [21]) scan_1e7).1
  exact ⟨x, hx, reach_orbit T_ok cls_ok x0_props.1 x0_props.2.2 hx⟩

end H163738M

namespace H163738

/-- **1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA halts from blank tape if and only if the orbit of `(0, [21])` under
the node map of the mirror certificate meets class 6285.** -/
theorem halts_iff_orbit :
    HaltsFromBlank ↔ ∃ k x, H163738M.orbit H163738M.cls (0, [21]) k = some x ∧ x.1 = 6285 := by
  rw [halts_iff_mirror, H163738M.halts_iff_orbit]

end H163738
