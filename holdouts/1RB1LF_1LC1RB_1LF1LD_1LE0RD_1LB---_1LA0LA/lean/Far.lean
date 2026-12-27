import Visits

/-!
# No halt in the first 10^295 steps

The run from blank tape: 48,766,073 steps on the list simulator, to a visit of the growing end after the last event at the
right end so far; then more than 2^493 visits by the program of `tools/lean/TM/DigitVisit.lean`.  The next visit that reaches the
last digit comes within 2^494 visits (computed).
-/

namespace H9123

open TM TM.DigitVisit

/-- Short words that come back after a few hits; `Rule.ok` checks each. -/
def rules : List Rule := [
  ⟨[4, 3], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 0, 3, 0, 0, 0], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 3], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[4, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 0, 3, 3], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[4, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 3], 4, 2, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 3], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 0, 0, 0], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩]

/-- How many visits (in pairs) the program makes at once. -/
def ladder : List Nat := (List.range 492).map (2 ^ ·) ++ [2 ^ 491]

set_option exponentiation.threshold 2000 in
theorem no_halt_10_295 : ∃ c, steps (10 ^ 295) init = some c :=
  far_sound moves (n := 48766073) (rules := rules) (f := 100000000) (v := 3) (l := ladder) (c := FCfg.blank .A)
    (by native_decide)

end H9123
