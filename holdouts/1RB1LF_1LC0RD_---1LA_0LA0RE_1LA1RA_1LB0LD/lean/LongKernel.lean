import OrbitFast
import OrbitTails

/-!
# No halt in the first 10^8180 steps, by Lean's kernel alone

`16 * 2^11 = 32,768` rounds of the proved round map from `(11, empty tail)`, by halving (`fast` in `OrbitFast.lean`).
`OrbitLong.lean` goes much further with compiled code (`native_decide`).
-/

namespace H176107.LongKernel

open TM

theorem passed : passes 100000 orbitTails 11 (10 ^ 8180) = true := by decide +kernel

/-- **The first 32,768 rounds do not halt, and the machine does not halt in its first 10^8180 steps** (kernel). -/
theorem long_run : (∃ x, orbitF 100000 (16 * 2 ^ 11) = .next x) ∧ ∃ c, steps (10 ^ 8180) init = some c :=
  no_halt_of_fast passed

end H176107.LongKernel
