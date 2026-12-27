import Visits

/-!
# No halt in the first 10^4450 steps

The run from blank tape: 38,496 steps on the list simulator, 107,335 visits by the program of `tools/lean/TM/DigitVisit.lean`
up to step 19,979,462,790, where a visit reaches the right end (the reset); 1,109,563,795 steps through it on the list
simulator, to the next word of pairs; then more than 2^7405 visits, by the same program.
-/

namespace H34090

open TM TM.DigitVisit

/-- Short words that come back after a few hits; `Rule.ok` checks each. -/
def rules : List Rule := [
  ⟨[4, 0, 3, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[4, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 0, 3, 3], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 3], 1, 0, 1⟩, ⟨[4, 0, 3, 0, 0, 0], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 3], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[3, 0, 0, 3], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 0, 3, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[4, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[3, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[4, 1, 0, 0, 1, 0, 0, 0, 3, 3], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 0, 3, 0, 0, 0], 1, 0, 1⟩]

/-- How many visits (in pairs) the program makes at once. -/
def ladder : List Nat := (List.range 148).map (fun i => 2 ^ (50 * i + 4)) ++ [2 ^ 7400, 2 ^ 7402, 2 ^ 7403, 2 ^ 7404]

set_option exponentiation.threshold 20000 in
theorem no_halt_10_4450 : ∃ c, steps (10 ^ 4450) init = some c :=
  far_after moves (n := 38496) (rules := rules) (f := 100000000) (v := 1)
    (l := [32768, 16384, 4096, 256, 128, 32, 2]) (v' := 1) (m := 1109563795) (rules' := rules) (f' := 100000000) (w := 3)
    (l' := ladder) (c := FCfg.blank .A) (by native_decide)

end H34090
