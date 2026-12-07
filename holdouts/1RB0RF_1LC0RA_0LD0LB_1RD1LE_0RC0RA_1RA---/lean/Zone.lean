import WallCycle
import Death

/-!
# One cycle of the zone behind a wall, for every first block

Hand-written. `wall_cycle` (first block at least 7) and `wall_small0` to `wall_small5` (first block 1 to 6)
together: with the zone written as `HZ W n m B` at the start of its pass R2 (counter `n`, first block `m`, second
block `B`), one cycle takes `HZ W (n + 1) (m + 1) (B + 11)` to `HZ W n m (B + 13)`, and every pair of the zone
moves by the drift rule. The two right turns of the zone are hypotheses, as in `wall_cycle`.
-/

namespace H118323
open TM

theorem zone_cycle (W : Tape) (n m B : Nat) (ws : List (Nat × Nat)) (R0 R1 R2 : Tape) (k2 k3 : Nat)
    (h2 : ∀ t, steps k2 ⟨U_R2 (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))), R0, .A⟩ = some ⟨t, cons false (cons false (cons false (cons true (cons false (cons true (cons false (cons true (R1)))))))), .B⟩)
    (h3 : ∀ t, steps k3 ⟨U_R3 (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t))))))))), R1, .F⟩ = some ⟨t, cons false (cons false (cons false (cons true (cons false (cons true (cons false (R2))))))), .B⟩) :
    ∃ j, steps j ⟨U_R2 (HZ W (n + 1) (m + 1) (B + 11)), inL_R2 (ws.map (fun pq : Nat × Nat => (pq.1 + 3, pq.2 + 2))) R0, .A⟩
      = some ⟨U_R2 (HZ W n m (B + 13)), inL_R2 (ws.map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 4))) R2, .A⟩ := by
  match m with
  | 0 => exact wall_small0 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | 1 => exact wall_small1 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | 2 => exact wall_small2 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | 3 => exact wall_small3 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | 4 => exact wall_small4 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | 5 => exact wall_small5 W n (B + 9) ws R0 R1 R2 k2 k3 h2 h3
  | a + 6 =>
    have h := wall_cycle W n a B ws R0 R1 R2 k2 k3 h2 h3
    rw [H_HZ, H_HZ] at h
    exact h

end H118323
