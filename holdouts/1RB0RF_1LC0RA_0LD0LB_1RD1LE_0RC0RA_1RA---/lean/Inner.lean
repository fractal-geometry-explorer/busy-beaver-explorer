import Birth
import Death

/-!
# Births of walls inside the zone behind a wall

Hand-written. In the zone behind a wall (`HZ W n m B` at the start of its pass R2) every pair moves by the drift rule
of `zone_cycle`: its first block shrinks by 2 each cycle. When a first block reaches -2, the pair and its left
neighbour read `OL1 x (y + 1) (D0 (Q + 3) ...)`, the same bad pair as at the left end (`birth`). The zone's pass R2
crosses it (`br2`), and pass L2 turns at it (`bturn`): a new wall is born inside the zone, and the zone left of it,
with the wall that encloses it, is frozen into the new wall's left part.
-/

namespace H118323
open TM

/-- A wall born inside the zone behind a wall, from the start of that zone's pass R2 to the first start of pass R2
behind the new wall. The right turn R2 to L2 of the enclosing zone is a hypothesis. -/
theorem birth_in (W : Tape) (n m B x y Q z w : Nat) (A vs : List (Nat × Nat)) (R0 R1 : Tape) (k1 : Nat)
    (h1 : ∀ t, steps k1 ⟨U_R2 (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))), R0, .A⟩ = some ⟨t, cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (R1)))))))), .B⟩) :
    ∃ k, steps k ⟨U_R2 (HZ W n m B),
        inL_R2 A (OL1 x (y + 1) (D0 (Q + 3) (cons false (cons false (cons true (cons false (cons true (cons false
          (inL_R2 (((z + 9, w) :: vs).map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) R0))))))))), .A⟩
      = some ⟨U_R2 (H (BW x (outL_R2 A (HZ W n m B))) y Q (z + 2)),
          inL_R2 (repair w vs) (cons true (rep (lastq w vs) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (cons true (R1)))))))))), .A⟩ := by
  have e1 := pass_R2 A (HZ W n m B) (OL1 x (y + 1) (D0 (Q + 3) (cons false (cons false (cons true (cons false (cons true (cons false
          (inL_R2 (((z + 9, w) :: vs).map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) R0)))))))))
  obtain ⟨k2, e2⟩ := br2 x y Q (outL_R2 A (HZ W n m B)) (inL_R2 (((z + 9, w) :: vs).map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) R0)
  have e3 := pass_R2 (((z + 9, w) :: vs).map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) (cons true (cons false (cons true (cons false (cons false (cons true (cons false (BL2 x y Q (outL_R2 A (HZ W n m B)))))))))) R0
  rw [glueL_R2_L2] at e3
  have e4 := h1 (inL_L2 ((z + 9, w) :: vs).reverse (BL2 x y Q (outL_R2 A (HZ W n m B))))
  have e5 := pass_L2 ((z + 9, w) :: vs).reverse (BL2 x y Q (outL_R2 A (HZ W n m B))) (cons false (cons false (cons true (cons false (cons true (cons false (cons true (R1))))))))
  rw [glueL_L2_R3, List.reverse_reverse] at e5
  have q6 : inL_R3 ((z + 9, w) :: vs) R1
      = rep (z + 9) [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (cons true (rep w [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (cons true (inL_R3 vs R1)))))))))))))))) := rfl
  rw [q6] at e5
  obtain ⟨k6, e6⟩ := bturn x y Q z (outL_R2 A (HZ W n m B))
    (cons true (rep w [false, true] (cons false (cons false (cons true (cons false (cons true (cons false (cons true (inL_R3 vs R1))))))))))
  have fin := steps_seq trans e1 (steps_seq trans e2 (steps_seq trans e3 (steps_seq trans e4 (steps_seq trans e5 e6))))
  rw [repair_R3_R2] at fin
  exact ⟨_, fin⟩

end H118323
