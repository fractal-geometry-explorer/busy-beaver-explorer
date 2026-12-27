import Mathlib

/-!
# The 2-adic valuation of `3^d − 1`

Used in Lemma 1 (the order of 3 modulo `2^(t+1)`, the size of the coefficient of `V`) and in Appendix A (the waiting
time `d_j + 3` at gap level `j`): `ν₂(3^d − 1)` is `1` for odd `d` and `2 + ν₂(d)` for even `d ≠ 0`.
-/

namespace Collatz

theorem mult_three_pow_sub_one_even {d : ℕ} (hd : d ≠ 0) (he : Even d) :
    multiplicity 2 (3 ^ d - 1) = 2 + multiplicity 2 d := by
  have h := Nat.multiplicity_pow_two_sub_one (x := 3) (n := d) (by norm_num) (by norm_num) hd he
  have h4 : multiplicity 2 (3 + 1) = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
    exact multiplicity_pow_self_of_prime Nat.prime_two.prime 2
  have h2 : multiplicity 2 (3 - 1) = 1 := by
    rw [show (3 - 1 : ℕ) = 2 by norm_num]
    exact multiplicity_self (Nat.finiteMultiplicity_iff.mpr (by decide))
  omega

theorem three_pow_odd_mod_four {d : ℕ} (ho : Odd d) : 3 ^ d % 4 = 3 := by
  obtain ⟨k, rfl⟩ := ho
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

theorem mult_three_pow_sub_one_odd {d : ℕ} (ho : Odd d) : multiplicity 2 (3 ^ d - 1) = 1 := by
  have h := three_pow_odd_mod_four ho
  have hpos : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  apply multiplicity_eq_of_dvd_of_not_dvd
  · simp only [pow_one]; omega
  · norm_num; omega

end Collatz
