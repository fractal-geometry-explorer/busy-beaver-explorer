import Walk

/-!
# No halt in the first `10^149,000,000` steps

264 jumps of `Walk.lean`, by `native_decide` with compiled code (`check_far.sh`, about 16 minutes).  Together they read 2.4 billion binary digits, one or three in a pass; the number
`n` ends with 75 million decimal digits.
-/

namespace H70770.Far

theorem no_halt_far : ∃ c, steps (10 ^ 149000000) init = some c :=
  no_halt_of_far (e := 74500000) (ts := plan 22) (by decide) (by native_decide) P_start

end H70770.Far

#print axioms H70770.Far.no_halt_far
