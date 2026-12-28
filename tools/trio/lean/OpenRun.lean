import NewBlock

/-!
# The widths 64,543,873,026 to 028, and the way on

In the first two the wipe of the long block is not needed: either the new block grows, or the glider writes the last pieces behind it. In
the third the new block shows 8 · 484 = 3872 exactly, and that number sends the glider for certain.
-/

namespace Trio

open TM

theorem k13 {a k : Nat} (h : 100 * a + 100 * k + 10000 ≤ 2 ^ k) : 13 ≤ k := by
  rcases Nat.lt_or_ge k 13 with h' | h'
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt h'); omega
  · exact h'

/-- The width in which the glider is certain to come: the second block shows 3872. -/
theorem sure_step {M D k u c : Nat} (hx : 2 ^ k = 2187 * u + 200) (hfact : wc M (shown M k) = (c, 0)) (hc : 1000 * c + 100000 ≤ 2 ^ k)
    (q1 : Fr (3 ^ M) (2 ^ k) 484) (q2 : Fr (3 ^ M) (2 ^ (k + 1)) 968) (hN : 10 ^ 14 ≤ 2 ^ k) (hD : k + 10 ≤ D) (h12 : 12 ≤ k) {B : Nat}
    (hB : 41 * B + D + 2 ^ k / 64 + 1000 ≤ 9 * 2 ^ k) :
    ∃ R', ZAns (sched3 (2 ^ (k + 1))) (us 6 (zblk M (low k % 3 ^ M) (us 6 (zblk D 3872 blank)))) R' ∧ Form4 M D B (k + 2) R' := by
  rw [show (10 : Nat) ^ 14 = 100000000000000 by decide] at hN
  obtain ⟨b0, h1, h2, h3, h4⟩ := nums hx (by decide) (by decide +kernel : ev 200 = (1, 33, 19)) hfact q1 q2 (by omega)
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hp : 2 ^ 13 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have g0 : gl 30 3872 = some (8, 6) := by decide +kernel
  have g1 := gl_ok 30 g0 (D - 8) (by
    exact Nat.lt_of_lt_of_le (by decide : 3872 < 3 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [(by omega : D - 8 + 2 + 6 = D), (by omega : D - 8 + 2 + 8 = D + 2)] at g1
  obtain ⟨Y, hY, gY⟩ := glide (B := B) (N := 2 ^ (k + 1)) (q := 8 * (8 * b0 - c) - (D + 2)) (by omega) (by omega)
  have g := inner (e := 0) (z := 3872) (q := 8 * 968) (j := k + 1) (by omega) (by omega) (by omega) g1
    (by omega : D + 2 ≤ 8 * (8 * b0 - c)) gY
  obtain ⟨_, _, _, a1⟩ := fr_low (l := 0) (by omega) q2 (by decide)
  obtain ⟨_, L2⟩ := low_bounds (k + 1) (by omega)
  refine ⟨_, h4 _ _ (us_word 6 _ (CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)) (by rw [dbls6]; exact g)),
    ⟨_, _, Y, Nat.mod_lt _ (pow3_pos M), ?_, ?_, rfl⟩⟩
  · rw [Nat.mul_assoc, e2]; omega
  · rw [e2, (by omega : 4 * 2 ^ k = 2 * 2 ^ (k + 1))]; exact hY

/-- Widths 64,543,873,026 to 028: at their end at the latest the tape is of the forms of `Behind.lean`. -/
theorem pass26 {M k c : Nat} {R : Tape} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) (hN' : 10 ^ 14 ≤ 2 ^ k)
    (h : Open M (k + 2) (fun D z => 2 ^ k ≤ 16 * D ∧ D ≤ 2 ^ (k + 1) + 4 ∧ z ≤ 4 * 2 ^ (k + 2)) R)
    (hx : 2 ^ (k + 4) % 2187 = 200) (hfact : wc M (shown M (k + 4)) = (c, 0))
    (hc : 1000 * c + 100000 ≤ 2 ^ (k + 4))
    (q1 : Fr (3 ^ M) (2 ^ (k + 4)) 484) (q2 : Fr (3 ^ M) (2 ^ (k + 5)) 968) :
    ∃ a D R', k + 4 ≤ a ∧ a ≤ k + 6 ∧ 2 ^ k ≤ 16 * D ∧ D ≤ 2 * 2 ^ a ∧ Form4 M D (2 ^ (k - 1)) a R' ∧
      Reach (k + 3) (front3 (k + 3) R) a (front3 a R') := by
  obtain ⟨D, z, ⟨d1, d2, d3⟩, rfl⟩ := h
  have hk := k13 hN
  have e0 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (1 + (k - 1)) := by congr 1; omega
    rw [this, Nat.pow_add]
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e4 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e5 : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e6 : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hN14 : 100000000000000 ≤ 2 ^ k := hN'
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (k - 1) := ⟨_, rfl⟩
  rw [← hB] at e0 ⊢
  have sure := fun D' => sure_step (B := B) (D := D') (arith_div hx) hfact hc q1 q2
  clear hx
  obtain ⟨R1, z1, h1⟩ := open_step (k := k + 3) (D := D) (z := z) (B := B) hM (k_small hN 3) (by omega) (by omega : z ≤ 4 * 2 ^ (k + 3)) (by omega)
    (Nat.mod_lt (low (k + 2)) (pow3_pos M))
  have r1 := reach3 (by omega) z1
  rcases h1 with ⟨D1, a1, a2, rfl⟩ | h1
  · have zb : 8 * (low (k + 3) / 3 ^ M) ≤ 4 * 2 ^ (k + 4) := by
      obtain ⟨_, L⟩ := low_bounds (k + 3) (by omega)
      have := Nat.div_le_self (low (k + 3)) (3 ^ M)
      omega
    obtain ⟨R2, z2, h2⟩ := open_step (k := k + 4) (D := D1) (B := B) hM (k_small hN 4) (by omega : k + 4 + 7 ≤ D1) zb (by omega)
      (Nat.mod_lt (low (k + 3)) (pow3_pos M))
    have r2 := r1.trans (reach3 (by omega) z2)
    rcases h2 with ⟨D2, a3, a4, rfl⟩ | h2
    · obtain ⟨t, _⟩ := fr_low (l := 0) (by omega) q1 (by decide)
      rw [t] at r2
      obtain ⟨R3, z3, h3⟩ := sure D2 (by omega) (by omega) (by omega) (by omega)
      exact ⟨k + 6, D2, R3, by omega, by omega, by omega, by omega, h3, r2.trans (reach3 (by omega) z3)⟩
    · exact ⟨k + 5, D1, R2, by omega, by omega, by omega, by omega, h2, r2⟩
  · exact ⟨k + 4, D, R1, by omega, by omega, by omega, by omega, h1, r1⟩

/-- From there to width `2^(k-5)`. -/
theorem passB {M D k a : Nat} {R : Tape} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) (h1 : k + 4 ≤ a) (h2 : a ≤ k + 6)
    (h3 : 2 ^ k ≤ 16 * D) (h4 : D ≤ 2 * 2 ^ a) (h : Form4 M D (2 ^ (k - 1)) a R) :
    ∃ R', Form4 M D (2 ^ (k - 1)) (2 ^ (k - 5)) R' ∧ Reach a (front3 a R) (2 ^ (k - 5)) (front3 (2 ^ (k - 5)) R') := by
  have hk := k13 hN
  have e0 : 2 ^ k = 32 * 2 ^ (k - 5) := by
    have : 2 ^ k = 2 ^ (5 + (k - 5)) := by congr 1; omega
    rw [this, Nat.pow_add]
  have e1 : 2 ^ (k - 1) = 16 * 2 ^ (k - 5) := by
    have : 2 ^ (k - 1) = 2 ^ (4 + (k - 5)) := by congr 1; omega
    rw [this, Nat.pow_add]
  have hN' := k_small hN (a - k)
  rw [(by omega : k + (a - k) = a)] at hN'
  have := climb4' (W := 2 ^ (k - 5)) hM hN' (by omega) h4 (by omega) h (2 ^ (k - 5) - a) (by omega)
  rwa [(by omega : a + (2 ^ (k - 5) - a) = 2 ^ (k - 5))] at this

end Trio
