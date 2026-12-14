import Replay
import OrbitCore

/-!
# 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD as an explicit node map

`OrbitCore.lean` turns the replay certificate into a function on nodes `(class, counts)`; here it is applied to
this machine's 185 classes.  The run from blank tape reaches the node `(0, [35])` (the class-0 tape
`F> 00001 (1000)^35 1010000100001`), and from there:

* `halts_iff_orbit`: the machine halts from blank tape if and only if the orbit of `(0, [35])` under `nextN cls`
  meets class 147, the halting shape H(P) = `F> 00001 (1000)^P 101000011011101` (P odd, P ≥ 21) — the only class
  with `isH` set.  The right side is a question about iterating an explicit, computable map on natural numbers.
* `no_halt_1e6`: the first 10^6 nodes of that orbit are all defined and none is in class 147, so the run from blank
  tape reaches its 10^6-th node without halting (`reach_node_1e6`).  The counts there have hundreds of digits.

Trust: the soundness of the map is checked by the kernel; `cls_ok` (the certificate) and `no_halt_1e6` are
`native_decide` evaluations.
-/

namespace H100726

open TM



theorem x0_props : NOk cls (0, [35]) ∧ isHN cls (0, [35]) = false ∧ Reach init (ncfg cls (0, [35])) := arrives_node T_ok arrive_ok

/-- Class 147 is the only halting class. -/
theorem onlyH_147 : onlyH cls 147 = true := by native_decide

theorem isHN_iff (x : Node) : isHN cls x = true ↔ x.1 = 147 := isHN_iff_of_onlyH onlyH_147 (by rw [cls_length]; decide) x

/-- **Halting from blank tape as an orbit question** on an explicit map of natural numbers. -/
theorem halts_iff_orbit : HaltsFromBlank ↔ ∃ k x, orbit cls (0, [35]) k = some x ∧ x.1 = 147 := by
  rw [halts_iff_orbit_of_checks T_ok cls_ok x0_props.1 x0_props.2.2]
  simp only [isHN_iff]

theorem scan_1e6 : scan cls (0, [35]) 1000000 = true := by native_decide

theorem no_halt_1e6 : ∀ k < 1000000, ∀ x, orbit cls (0, [35]) k = some x → x.1 ≠ 147 := by
  intro k hk x hx
  have := (scan_sound cls 1000000 (0, [35]) scan_1e6).2 k hk x hx
  intro e
  rw [(isHN_iff x).2 e] at this
  cases this

/-- The run from blank tape reaches the 10^6-th node of the orbit (so it does not halt before). -/
theorem reach_node_1e6 : ∃ x, orbit cls (0, [35]) 1000000 = some x ∧ Reach init (ncfg cls x) := by
  obtain ⟨x, hx⟩ := (scan_sound cls 1000000 (0, [35]) scan_1e6).1
  exact ⟨x, hx, reach_orbit T_ok cls_ok x0_props.1 x0_props.2.2 hx⟩

end H100726
