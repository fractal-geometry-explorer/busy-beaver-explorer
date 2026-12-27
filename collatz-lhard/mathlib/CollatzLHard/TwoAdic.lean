import CollatzLHard.Basic
import CollatzLHard.Parity

/-!
# The Collatz map on the 2-adic integers, and records with offsets in `Z[1/3]`

The draft's records are affine forms `b + 3^a H` with `b ∈ Z[1/3]` (or any 2-adic integer), exponents `a` that may
be negative after centering, and a 2-adic variable `H`.  This file sets up `T` on `ℤ_[2]`:

* `par x` is `0` or `1` as `2 ∣ x` or not; `two_T`: `2 T x = 3^(par x) x + par x`, which determines `T x`;
* `shift`: the affine shift law `Tⁿ(x + 2ⁿ h) = Tⁿ x + 3^(uₙ x) h` on `ℤ_[2]`;
* `chunk`: **the substitution (3)–(4)**: with `H = r + 2^k 3^(−s) H'`, the record `b + 3^a H` becomes
  `b' + 3^(a') H'` after `k` steps, `b' = T^k(b + 3^a r)`, `a' = a + u_k(b + 3^a r) − s`, for every `H'`;
* `par_cast`, `T_cast`, `un_cast`: on integers, everything agrees with `Basic`;
* `un_mod`: the odd count over `L` steps depends only on the value modulo `2^L`, so Lemma 1's statements about
  integer offsets apply to any 2-adic offsets (`un_eq_int`).
-/

namespace Collatz.Adic

abbrev Z2 : Type := ℤ_[2]

open Classical

theorem two_dvd_iff_norm (x : Z2) : (2 : Z2) ∣ x ↔ ‖x‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd]; norm_cast

theorem dvd_or (x : Z2) : (2 : Z2) ∣ x ∨ (2 : Z2) ∣ x - 1 := by
  obtain ⟨n, hn, h⟩ := PadicInt.exists_mem_range x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  interval_cases n
  · left; simpa using h
  · right; simpa using h

theorem not_two_dvd_one : ¬ (2 : Z2) ∣ 1 := by
  rw [two_dvd_iff_norm]; simp

theorem not_two_dvd_three_pow (n : ℕ) : ¬ (2 : Z2) ∣ 3 ^ n := by
  rw [two_dvd_iff_norm, norm_pow]
  have : ‖(3 : Z2)‖ = 1 := by
    have := (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by norm_num)
    exact_mod_cast this
  rw [this, one_pow]; exact lt_irrefl 1

/-- Parity bit. -/
noncomputable def par (x : Z2) : ℕ := if (2 : Z2) ∣ x then 0 else 1

theorem par_le (x : Z2) : par x ≤ 1 := by unfold par; split_ifs <;> omega

theorem two_dvd_sub_par (x : Z2) : (2 : Z2) ∣ x - par x := by
  unfold par; split_ifs with h
  · simpa using h
  · rcases dvd_or x with h' | h'
    · exact absurd h' h
    · simpa using h'

theorem two_dvd_step (x : Z2) : (2 : Z2) ∣ 3 ^ par x * x + par x := by
  have h := two_dvd_sub_par x
  have hp := par_le x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h1
  · rw [h0] at h ⊢; simpa using h
  · rw [h1] at h ⊢
    obtain ⟨y, hy⟩ := h
    exact ⟨3 * y + 2, by push_cast at hy ⊢; linear_combination 3 * hy⟩

/-- One step of the Collatz map on `ℤ_[2]`. -/
noncomputable def T (x : Z2) : Z2 := Classical.choose (two_dvd_step x)

theorem two_T (x : Z2) : 2 * T x = 3 ^ par x * x + par x := (Classical.choose_spec (two_dvd_step x)).symm

theorem cancel_two {a b : Z2} (h : 2 * a = 2 * b) : a = b := mul_left_cancel₀ two_ne_zero h

theorem par_add_two_mul (x m : Z2) : par (x + 2 * m) = par x := by
  unfold par
  have : (2 : Z2) ∣ x + 2 * m ↔ (2 : Z2) ∣ x := by
    constructor
    · intro h; have := dvd_sub h (dvd_mul_right 2 m); simpa using this
    · intro h; exact dvd_add h (dvd_mul_right 2 m)
  simp only [this]

theorem T_add_two_mul (x m : Z2) : T (x + 2 * m) = T x + 3 ^ par x * m := by
  apply cancel_two
  rw [two_T, par_add_two_mul, mul_add (2 : Z2) (T x), two_T]; ring

theorem par_add_odd (x : Z2) (o : Z2) (ho : ¬ (2 : Z2) ∣ o) : par (x + o) = 1 - par x := by
  unfold par
  rcases dvd_or o with h | h
  · exact absurd h ho
  · by_cases hx : (2 : Z2) ∣ x
    · have : ¬ (2 : Z2) ∣ x + o := by
        intro h'; apply ho; have := dvd_sub h' hx; simpa using this
      simp [hx, this]
    · rcases dvd_or x with h' | h'
      · exact absurd h' hx
      · have : (2 : Z2) ∣ x + o := by
          obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
          exact ⟨a + b + 1, by linear_combination ha + hb⟩
        simp [hx, this]

/-! ## Iterates and the shift law -/

noncomputable def Tn : ℕ → Z2 → Z2
  | 0, x => x
  | k + 1, x => Tn k (T x)

noncomputable def un : ℕ → Z2 → ℕ
  | 0, _ => 0
  | k + 1, x => par x + un k (T x)

theorem shift (k : ℕ) : ∀ (x h : Z2), Tn k (x + 2 ^ k * h) = Tn k x + 3 ^ un k x * h ∧
    un k (x + 2 ^ k * h) = un k x := by
  induction k with
  | zero => intro x h; simp [Tn, un]
  | succ k ih =>
    intro x h
    have e : x + 2 ^ (k + 1) * h = x + 2 * (2 ^ k * h) := by ring
    have hT : T (x + 2 ^ (k + 1) * h) = T x + 2 ^ k * (3 ^ par x * h) := by rw [e, T_add_two_mul]; ring
    have hp : par (x + 2 ^ (k + 1) * h) = par x := by rw [e, par_add_two_mul]
    obtain ⟨h1, h2⟩ := ih (T x) (3 ^ par x * h)
    refine ⟨?_, ?_⟩
    · simp only [Tn, un]; rw [hT, h1, pow_add]; ring
    · simp only [un, hT, h2, hp]

theorem Tn_shift (k : ℕ) (x h : Z2) : Tn k (x + 2 ^ k * h) = Tn k x + 3 ^ un k x * h := (shift k x h).1
theorem un_shift (k : ℕ) (x h : Z2) : un k (x + 2 ^ k * h) = un k x := (shift k x h).2

/-! ## Records with unit slopes: the substitution (3)–(4) -/

theorem isUnit_three : IsUnit (3 : Z2) := by
  rw [PadicInt.isUnit_iff]
  have := (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by norm_num)
  exact_mod_cast this

/-- `3` as a unit of `ℤ_[2]`. -/
noncomputable def u3 : Z2ˣ := isUnit_three.unit

theorem u3_val : ((u3 : Z2ˣ) : Z2) = 3 := rfl

/-- `3^a` for an integer exponent. -/
noncomputable def p3 (a : ℤ) : Z2 := ((u3 ^ a : Z2ˣ) : Z2)

theorem p3_add (a b : ℤ) : p3 (a + b) = p3 a * p3 b := by simp [p3, zpow_add]

theorem p3_nat (n : ℕ) : p3 n = 3 ^ n := by simp [p3, u3_val]

/-- **The substitution (3)–(4).**  With `H = r + 2^k 3^(−s) H'`, the record `b + 3^a H` after `k` steps is
`b' + 3^(a') H'` with `b' = T^k(b + 3^a r)` and `a' = a + u_k(b + 3^a r) − s`, and its odd count is
`u_k(b + 3^a r)`, for every `H'`. -/
theorem chunk (k : ℕ) (b r : Z2) (a s : ℤ) (H' : Z2) :
    Tn k (b + p3 a * (r + 2 ^ k * p3 (-s) * H')) =
      Tn k (b + p3 a * r) + p3 (a + un k (b + p3 a * r) - s) * H' ∧
    un k (b + p3 a * (r + 2 ^ k * p3 (-s) * H')) = un k (b + p3 a * r) := by
  have e : b + p3 a * (r + 2 ^ k * p3 (-s) * H') = (b + p3 a * r) + 2 ^ k * (p3 a * p3 (-s) * H') := by ring
  rw [e, Tn_shift, un_shift]
  refine ⟨?_, rfl⟩
  rw [show a + un k (b + p3 a * r) - s = un k (b + p3 a * r) + (a + -s) by ring, p3_add, p3_add, p3_nat]
  ring

/-! ## Agreement with the integer map -/

theorem two_dvd_cast (x : ℤ) : (2 : Z2) ∣ (x : Z2) ↔ x % 2 = 0 := by
  rw [two_dvd_iff_norm]
  have := PadicInt.norm_int_lt_one_iff_dvd (p := 2) x
  push_cast at this
  rw [this]; omega

theorem par_cast (x : ℤ) : par (x : Z2) = Collatz.par x := by
  unfold par Collatz.par
  simp only [two_dvd_cast]

theorem T_cast (x : ℤ) : T (x : Z2) = (Collatz.T x : Z2) := by
  apply cancel_two
  rw [two_T, par_cast]
  have := Collatz.two_T x
  have h : ((2 * Collatz.T x : ℤ) : Z2) = ((3 ^ Collatz.par x * x + Collatz.par x : ℤ) : Z2) := by rw [this]
  push_cast at h; rw [h]

theorem Tn_cast : ∀ (k : ℕ) (x : ℤ), Tn k (x : Z2) = (Collatz.Tn k x : Z2) ∧ un k (x : Z2) = Collatz.un k x := by
  intro k
  induction k with
  | zero => intro x; simp [Tn, un, Collatz.Tn, Collatz.un]
  | succ k ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (Collatz.T x)
    simp only [Tn, un, Collatz.Tn, Collatz.un, T_cast, h1, h2, par_cast]
    constructor <;> trivial

/-- The parity at time `t` depends only on the value modulo `2^(t+1)`. -/
theorem par_Tn_mod (t : ℕ) (y k : Z2) : par (Tn t (y + 2 ^ (t + 1) * k)) = par (Tn t y) := by
  rw [show y + 2 ^ (t + 1) * k = y + 2 ^ t * (2 * k) by ring, Tn_shift,
    show (3 : Z2) ^ un t y * (2 * k) = 2 * (3 ^ un t y * k) by ring, par_add_two_mul]

/-- The odd count over `L` steps depends only on the value modulo `2^L`. -/
theorem un_mod : ∀ (L : ℕ) (y k : Z2), un L (y + 2 ^ L * k) = un L y := fun L y k => un_shift L y k

/-- **Integer representatives.**  For a 2-adic value `y` and an integer `n ≡ y (mod 2^L)`, the odd counts over `L`
steps agree. -/
theorem un_eq_int (L : ℕ) (y : Z2) (n : ℤ) (h : (2 : Z2) ^ L ∣ y - n) : un L y = Collatz.un L n := by
  obtain ⟨k, hk⟩ := h
  rw [show y = (n : Z2) + 2 ^ L * k by linear_combination hk, un_mod, (Tn_cast L n).2]

theorem exists_int_rep (L : ℕ) (y : Z2) : ∃ n : ℕ, (2 : Z2) ^ L ∣ y - n := by
  refine ⟨y.appr L, ?_⟩
  have := PadicInt.appr_spec L y
  rw [Ideal.mem_span_singleton] at this
  exact_mod_cast this

end Collatz.Adic
