import OrbitFast

/-!
# No halt in the first 10^32740 steps, by Lean's kernel alone

`16 * 2^13 = 131,072` steps of the proved map `next` from `(0, 0)`, by halving (`fast` in `OrbitFast.lean`).
`OrbitLong.lean` goes much further with compiled code (`native_decide`).
-/

namespace H141950.LongKernel

open TM

theorem passed : passes 13 (10 ^ 32740) = true := by decide +kernel

/-- **The first 131,072 macro steps stay inside the rules, and the machine does not halt in its first 10^32740 steps** (kernel). -/
theorem long_run : orb (16 * 2 ^ 13) ≠ none ∧ ∃ c, steps (10 ^ 32740) init = some c :=
  no_halt_of_fast passed

end H141950.LongKernel
