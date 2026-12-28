import FastRound

/-!
# No halt in the first 10^29515 steps

1,000,000 rounds of the proved round program on groups of calls (`farRounds`, `FastRound.lean`) from the first round
start, by compiled evaluation (`native_decide`, about 10 minutes with compiled code loaded; `check_big.sh`, not part of
`check.sh`).
-/

namespace H147183

theorem far_big : (farRounds 1000000 0 [(.P, 1)] z0 0).any (fun x => decide (10 ^ 29515 ≤ x.2.2)) = true := by
  native_decide

/-- No halt in the first 10^29515 steps. -/
theorem no_halt_big : ∃ c, steps (10 ^ 29515) init = some c := no_halt_of_farRounds far_big

end H147183
