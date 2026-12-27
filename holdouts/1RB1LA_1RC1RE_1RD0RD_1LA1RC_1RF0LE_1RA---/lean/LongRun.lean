import Checkpoint

/-!
# No halt in the first 10^688695 steps: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The one long evaluation (`reach_ok`, 700 million moves of the checked simulator) and what follows from it.  Check it
with compiled code loaded: `lean/check_long.sh`.
-/

namespace H60438

open TM

/-- 699,995,313 units of fuel take the simulator from blank tape to a checkpoint about step 8 * 10^15.  Its tape is the model tape
with the levels `top`, the counter `beta` and a stock of 6,291,404 = 11 * 571945 + 9 words, and `beta` takes 571,945 packets. -/
theorem reach_ok : reach 699995313 top 3 571945 beta = true := by native_decide

theorem ten_le : 10 ^ 688695 ≤ 4 ^ (9 + 2 * 571945) := by
  apply Nat.le_of_ble_eq_true
  decide +kernel

/-- **No halt in the first 10^688695 steps from blank tape.** -/
theorem long_run (n : Nat) (h : n ≤ 10 ^ 688695) : ∃ c, steps n init = some c :=
  all_steps (long_run_of _ _ _ _ _ reach_ok) n (Nat.le_trans h ten_le)

end H60438

#print axioms H60438.long_run
