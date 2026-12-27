import OrbitRun

/-!
# 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD: no halt in the first 10^67,075,000 steps

`16 * 2^24 = 2^28 = 268,435,456` rounds of the proved round map from `(11, empty tail)`, by halving (`fast` in
`OrbitFast.lean`), evaluated by `native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H176107

/-- The first `2^28` rounds do not halt, and the round after them passes step `10^67,075,000`. -/
theorem orbit_long : (∃ x, orbitF 100000 (16 * 2 ^ 24) = .next x) ∧ ∃ c, steps longN init = some c :=
  no_halt_of_fast (by native_decide : longOK = true)

end H176107
