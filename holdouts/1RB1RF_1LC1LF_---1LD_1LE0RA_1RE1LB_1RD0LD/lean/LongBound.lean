import SizeMap

/-!
# No halt in the first 10^4000 steps

The map on sizes of `SizeMap.lean`, proved there, run for 110 million operations by `native_decide`.  `check_big.sh` loads the
compiled code of the modules first (`tools/lean/check_native.sh`); the interpreter would need far longer.
-/

namespace H25899

open TM

theorem long_run : ∃ t c, 10 ^ 4000 ≤ t ∧ steps t init = some c :=
  steps_of_freaches (n := 110000000) (by native_decide)

end H25899

#print axioms H25899.long_run
