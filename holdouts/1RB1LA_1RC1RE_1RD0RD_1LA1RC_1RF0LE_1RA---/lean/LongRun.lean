import WholeStock
import SecondStock

/-!
# No halt in the first 10^688695 steps, and the next stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The one long evaluation (`reach_ok`, 700 million moves of the checked simulator) and what follows from it.  Check it
with compiled code loaded: `lean/check_long.sh`.
-/

namespace H60438

open TM It

/-- The counter `beta` and the 1,572,810 swept words w beyond it (kind 3: what is left of them is not described). -/
def betaZ : List It := beta ++ [.zone 2 1572810 3]

/-- 699,995,313 units of fuel take the simulator from blank tape to a checkpoint about step 8 * 10^15.  Its tape is the model tape
with the levels `top`, the counter `betaZ` and a stock of 6,291,404 = 11 * 571945 + 9 words, and `betaZ` takes 571,945 packets. -/
theorem reach_ok : reach 699995313 top 3 571945 betaZ = true := by native_decide

theorem ten_le : 10 ^ 688695 ≤ 4 ^ (9 + 2 * 571945) := by
  apply Nat.le_of_ble_eq_true
  decide +kernel

/-- **No halt in the first 10^688695 steps from blank tape.** -/
theorem long_run (n : Nat) (h : n ≤ 10 ^ 688695) : ∃ c, steps n init = some c :=
  all_steps (long_run_of _ _ _ _ _ reach_ok) n (Nat.le_trans h ten_le)

/-- The end of the first stock, computed: 571,945 packets, 2,287,796 steps of the conversion, and three packets of the last window. -/
theorem end_ok : (itN 571945 betaZ).bind (endN 2287789 [1, 1, 1] 0) = some (e2, gamma) := by native_decide

/-- **The machine's own first stock is used up, and the next one starts with 2,287,789 words.**  The run from blank tape gets there
after at least 4^1143900 steps, with 1,143,903 levels at digit 0. -/
theorem second_stock : ∃ s f L, 4 ^ 1143900 ≤ s ∧ Row 1143903 f ∧
    steps s init = some (ckpt (f (app (BL 0) (rep 2287789 wL (app e2 (encN gamma L)))))) := by
  have h := next_stock_of _ _ _ _ _ _ _ _ _ _ reach_ok end_ok
  rw [show top.length = 9 from rfl, show 9 + 2 * 571945 + 1 = 1143900 by omega, show 9 + 1 + 2 * 571945 + 3 = 1143903 by omega] at h
  exact h

/-- The tape left of the second stock, computed: 207,980 crossings are answered. -/
theorem second_ok : chain2.isSome = true := by native_decide

/-- The second stock lasts for 207,980 rounds of two levels each. -/
theorem longer_run_of : ∃ s c, 4 ^ (1143903 + 2 * 207979) ≤ s ∧ steps s init = some c := by
  obtain ⟨s1, f1, L, -, r1, k1⟩ := second_stock
  exact run_on (q := 207979) r1 (second_answers second_ok L) k1

theorem ten_le2 : 10 ^ 939129 ≤ 4 ^ (1143903 + 2 * 207979) := by
  apply Nat.le_of_ble_eq_true
  decide +kernel

/-- **No halt in the first 10^939129 steps from blank tape.** -/
theorem longer_run (n : Nat) (h : n ≤ 10 ^ 939129) : ∃ c, steps n init = some c :=
  all_steps longer_run_of n (Nat.le_trans h ten_le2)

end H60438

#print axioms H60438.long_run
#print axioms H60438.second_stock
#print axioms H60438.longer_run
