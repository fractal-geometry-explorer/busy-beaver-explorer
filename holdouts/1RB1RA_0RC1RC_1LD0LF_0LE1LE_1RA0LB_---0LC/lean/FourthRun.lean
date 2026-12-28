import Fourth

/-!
# No halt in the first `2^(2^82,000,000)` steps

The third epoch, 140,180,848 rounds, by `native_decide` with compiled code (`check_far.sh`, 27 seconds).
-/

namespace H24009

theorem no_halt_far : ∃ c, steps (2 ^ 2 ^ 82000000) init = some c :=
  no_halt_of_above third (e := 82000003) (by decide) (by native_decide)

end H24009

#print axioms H24009.no_halt_far
