import Late
import SieveAll

/-!
# 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE: no halt in the first `2^(10^10)` steps

`SieveAll` (in `tools/lean/PowSieve`) runs the walk back from every threshold `h t` with `600 ≤ t < 10^10`, with
`native_decide`.  So a halt needs a landing on some `h t` with `t ≥ 10^10`.
-/

namespace H167198

open TM TM.PowSieve

/-- A halt needs a tape with more than `4·2^(10^10)` cells. -/
theorem halt_late_long (hh : HaltsFromBlank) : ∃ m c n, steps m init = some c ∧ 4 * 2 ^ (10 ^ 10) < n ∧ n ≤ m :=
  halt_late (T := 10 ^ 10) (by decide) (by decide) clear_all hh

/-- **No halt in the first `2^(10^10)` steps**, a number with more than 3 billion digits. -/
theorem no_halt_long : ∀ s, s ≤ 2 ^ (10 ^ 10) → ∃ c, steps s init = some c :=
  runs_past (T := 10 ^ 10) (by decide) (by decide) clear_all

end H167198

#print axioms H167198.no_halt_long
