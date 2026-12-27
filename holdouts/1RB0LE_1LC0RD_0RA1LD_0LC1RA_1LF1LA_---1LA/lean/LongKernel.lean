import TailBound

/-!
# No halt in the first 2^(10^253) steps, by Lean's kernel alone

`2^11 = 2,048` rounds of the proved round map from main run 11, by halving (`fast` in `RoundMap.lean`); the main run is
then so much longer than the tail that `TailBound.lean` gives a double exponential bound.  `RoundLong.lean` goes much
further with compiled code (`native_decide`).
-/

namespace H30875.LongKernel

open TM

/-- The exponent in `long_run`. -/
def j₁ : Nat := 10 ^ 253

theorem passed : ratioOK 1000000000 11 j₁ = true := by decide +kernel

/-- **No halt in the first 2^(10^253) steps** (kernel: 2,048 rounds, then the bound of `TailBound.lean`). -/
theorem long_run : ∃ c, steps (2 ^ j₁) init = some c :=
  no_halt_of_ratioOK passed

end H30875.LongKernel
