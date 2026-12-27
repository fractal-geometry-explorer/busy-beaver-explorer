import CarryLink

/-!
# 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF: no halt in the first 10^60 steps

The first 70 digits are settled for all time, each by a finite check; then the digits above run on the beginning of what
the 70th lets through, until the 97th gets its first wave, of size at least 2^101.  None of these first waves has size 1.
`native_decide` (trusts Lean's compiler): `check_long.sh`.
-/

namespace H41157

open TM TM.CarryWave

set_option maxHeartbeats 0 in
theorem far_native : far 61 15 [(26, 0, 9, 4), (13, 0, 2, 2), (9, 6, 4, 2)]
    [(5, 4), (5, 4), (2, 2), (2, 2), (4, 4), (4, 4), (5, 5), (4, 4), (4, 4), (4, 4), (1, 1), (1, 1), (1, 1),
      (2, 2), (2, 2), (1, 1), (4, 4), (4, 4), (2, 2), (4, 4), (4, 4), (1, 1), (5, 5), (4, 4), (1, 1), (1, 1),
      (4, 4), (5, 5), (4, 4), (2, 2), (5, 5), (5, 5), (1, 1), (4, 4), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2),
      (4, 4), (2, 2), (2, 2), (1, 1), (2, 2), (4, 4), (1, 1), (5, 5), (4, 4), (4, 4), (1, 1), (1, 1), (4, 4),
      (1, 1), (2, 2), (1, 1), (2, 2), (4, 4), (2, 2), (5, 5), (4, 4), (4, 4), (4, 4), (4, 4), (5, 5), (4, 4),
      (4, 4), (4, 4)] (2 ^ 101) = true := by native_decide

/-- **No halt in the first 10^60 steps from blank tape.** -/
theorem long_run (t : Nat) (h : t ≤ 10 ^ 60) : ∃ e, steps t init = some e :=
  lasts_of_far (by decide) far_native (by decide) (Nat.le_trans h (by decide))

end H41157

#print axioms H41157.long_run
