import CollatzLHard.Basic
import CollatzLHard.Probability

/-!
# Terras' bijection: each parity stream is a stream of fair bits

`pv L x` is the vector of the parities of `x, T x, …, T^(L−1) x`.

* `pv_shift`: it depends only on `x mod 2^L`.
* `pv_inj`: two residues in `[0, 2^L)` with the same parity vector are equal.
* `pv_bij`: so `x ↦ pv L x` is a bijection from `[0, 2^L)` onto all `2^L` bit vectors (Terras 1976).
* `pv_affine_bij`: the same holds for `x = b + 3^a H` as `H` runs over `[0, 2^L)`: this is the draft's "for fair low
  bits of `H`, each individual parity stream is a sequence of independent fair bits".
* `odd_count_tail`: so Hoeffding applies to each record's odd count: at most `2^L exp(−2c²/L)` residues `H` give
  `u_L(b + 3^a H) ≥ L/2 + c`.
-/

namespace Collatz

/-- The parity vector of the first `L` steps. -/
def pv : (L : ℕ) → ℤ → (Fin L → Bool)
  | 0, _ => Fin.elim0
  | L + 1, x => Fin.cons (decide (par x = 1)) (pv L (T x))

theorem pv_shift (L : ℕ) : ∀ x h : ℤ, pv L (x + 2 ^ L * h) = pv L x := by
  induction L with
  | zero => intro x h; funext i; exact i.elim0
  | succ L ih =>
    intro x h
    have e : x + 2 ^ (L + 1) * h = x + 2 * (2 ^ L * h) := by ring
    simp only [pv, e, par_add_two_mul, T_add_two_mul]
    rw [show 3 ^ par x * (2 ^ L * h) = 2 ^ L * (3 ^ par x * h) by ring, ih]

/-- **Injectivity.** -/
theorem pv_inj (L : ℕ) : ∀ x y : ℤ, pv L x = pv L y → (2 : ℤ) ^ L ∣ x - y := by
  induction L with
  | zero => intro x y _; simp
  | succ L ih =>
    intro x y hxy
    simp only [pv] at hxy
    have h0 := congrFun hxy 0
    simp only [Fin.cons_zero] at h0
    have hp : par x = par y := by
      have := par_le x; have := par_le y
      by_cases hx : par x = 1 <;> by_cases hy : par y = 1 <;> simp_all; omega
    have hrest : pv L (T x) = pv L (T y) := by
      funext i; have := congrFun hxy i.succ; simpa using this
    have hd := ih _ _ hrest
    have h2x := two_T x; have h2y := two_T y
    rw [hp] at h2x
    -- 3^b (x − y) = 2 (T x − T y)
    have key : (3 : ℤ) ^ par y * (x - y) = 2 * (T x - T y) := by linear_combination h2y - h2x
    have h2 : (2 : ℤ) ^ (L + 1) ∣ 3 ^ par y * (x - y) := by
      rw [key, pow_succ, mul_comm (2 ^ L)]; exact mul_dvd_mul_left 2 hd
    have hc : IsCoprime ((2 : ℤ) ^ (L + 1)) (3 ^ par y) := by
      apply IsCoprime.pow; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact hc.dvd_of_dvd_mul_left h2

/-- **Terras' bijection** on the residues `[0, 2^L)`. -/
theorem pv_bij (L : ℕ) : Function.Bijective (fun n : Fin (2 ^ L) => pv L (n : ℤ)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro n m h
  have hd := pv_inj L _ _ h
  have hn := n.isLt; have hm := m.isLt
  apply Fin.ext
  have h1 : ((n : ℕ) : ℤ) < 2 ^ L := by exact_mod_cast hn
  have h2 : ((m : ℕ) : ℤ) < 2 ^ L := by exact_mod_cast hm
  obtain ⟨k, hk⟩ := hd
  have : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · nlinarith [Int.natCast_nonneg (n : ℕ), Int.natCast_nonneg (m : ℕ)]
    · nlinarith [Int.natCast_nonneg (n : ℕ), Int.natCast_nonneg (m : ℕ)]
  subst this
  omega

/-- **Each record's parity stream is fair**: for integers `b` and `a`, `H ↦ pv L (b + 3^a H)` is a bijection from
`[0, 2^L)` onto the bit vectors. -/
theorem pv_affine_bij (L a : ℕ) (b : ℤ) :
    Function.Bijective (fun n : Fin (2 ^ L) => pv L (b + 3 ^ a * (n : ℤ))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro n m h
  have hd := pv_inj L _ _ h
  rw [show b + 3 ^ a * (n : ℤ) - (b + 3 ^ a * (m : ℤ)) = 3 ^ a * ((n : ℤ) - m) by ring] at hd
  have hc : IsCoprime ((2 : ℤ) ^ L) (3 ^ a) := by
    apply IsCoprime.pow; rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have hd' := hc.dvd_of_dvd_mul_left hd
  obtain ⟨k, hk⟩ := hd'
  have hn := n.isLt; have hm := m.isLt
  have h1 : ((n : ℕ) : ℤ) < 2 ^ L := by exact_mod_cast hn
  have h2 : ((m : ℕ) : ℤ) < 2 ^ L := by exact_mod_cast hm
  have : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · nlinarith [Int.natCast_nonneg (n : ℕ), Int.natCast_nonneg (m : ℕ)]
    · nlinarith [Int.natCast_nonneg (n : ℕ), Int.natCast_nonneg (m : ℕ)]
  subst this
  exact Fin.ext (by omega)

theorem un_eq_ones (L : ℕ) : ∀ x : ℤ, (un L x : ℝ) = ones (pv L x) := by
  induction L with
  | zero => intro x; simp [un, ones]
  | succ L ih =>
    intro x
    simp only [un, pv, ones, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Nat.cast_add, ih (T x), ones]
    congr 1
    have := par_le x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]

/-- **Hoeffding for one record's odd count.** -/
theorem odd_count_tail (L a : ℕ) (b : ℤ) (hL : 0 < L) (c : ℝ) (hc : 0 ≤ c) :
    ((Finset.univ.filter (fun n : Fin (2 ^ L) => (L : ℝ) / 2 + c ≤ un L (b + 3 ^ a * (n : ℤ)))).card : ℝ) ≤
      2 ^ L * Real.exp (-2 * c ^ 2 / L) := by
  have hb := pv_affine_bij L a b
  set e := Equiv.ofBijective _ hb
  have : (Finset.univ.filter (fun n : Fin (2 ^ L) => (L : ℝ) / 2 + c ≤ un L (b + 3 ^ a * (n : ℤ)))).card =
      (Finset.univ.filter (fun x : Fin L → Bool => (L : ℝ) / 2 + c ≤ ones x)).card := by
    apply Finset.card_bij (fun n _ => e n)
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      change (L : ℝ) / 2 + c ≤ ones (pv L (b + 3 ^ a * ((n : ℕ) : ℤ)))
      rw [← un_eq_ones]; exact hn
    · intro n _ m _ h; exact e.injective h
    · intro x hx
      refine ⟨e.symm x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have := un_eq_ones L (b + 3 ^ a * ((e.symm x : Fin (2 ^ L)) : ℤ))
      have he : pv L (b + 3 ^ a * ((e.symm x : Fin (2 ^ L)) : ℤ)) = x := by
        have := e.apply_symm_apply x; exact this
      rw [this, he]; exact hx
  rw [this]
  exact chernoff_count L hL c hc

end Collatz
