import MapRun

/-! # 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD: no halt in the first 10^2500 steps

Evaluated by `native_decide`: the proved map (`MapRun.lean`) meets a state with N, k ≥ 10^1250. Checked by `check_far.sh`, about seven minutes. -/

namespace H69875

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
set_option maxHeartbeats 0 in
theorem no_halt_2500 : ∃ c, steps (10 ^ 2500) init = some c := by
  obtain ⟨c, h⟩ := no_halt (B := 10 ^ 1250) (n := 10 ^ 12) (by native_decide)
  obtain ⟨m, hm⟩ : ∃ m, 15 * (10 ^ 1250 * 10 ^ 1250) = 10 ^ 2500 + m :=
    Nat.exists_eq_add_of_le (by rw [← Nat.pow_add]; show 10 ^ 2500 ≤ 15 * 10 ^ 2500; omega)
  rw [hm] at h
  exact steps_prefix _ m h

end H69875

#print axioms H69875.no_halt_2500
