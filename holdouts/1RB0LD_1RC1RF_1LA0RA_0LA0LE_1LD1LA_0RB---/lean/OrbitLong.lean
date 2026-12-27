import OrbitNum

/-!
# 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---: no halt in the first 10^134151000 steps

`16 * 2^25 = 2^29` steps of the proved map `next` from `(0, 0)`, by halving (`fast` in `OrbitFast.lean`), evaluated by
`native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H141950

/-- The first `2^29` macro steps stay inside the rules, and the next one passes step `10^134151000`. -/
theorem orbit_long : orb (16 * 2 ^ 25) ≠ none ∧ ∃ c, steps longN init = some c :=
  no_halt_of_fast (by native_decide : longOK = true)

end H141950
