import Mathlib
/-!
# The Collatz map and the affine shift law

`T x = x/2` for even `x` and `(3x+1)/2` for odd `x`, on all integers (the draft works in the 2-adic integers; every
statement here is about finitely many low bits, so integers are enough).  `Tn k x` applies `T` `k` times and `un k x`
counts the odd inputs among those `k` steps.

* `T_add_two_mul`: adding `2m` to the input adds `3^b m` to the output (`b` the parity) and keeps the parity.
* `shift`: the affine shift law, equation (2) of the draft: `Tn k (x + 2^k h) = Tn k x + 3^(un k x) h`, and the odd
  count does not change.
* `affine_form`: `2^k Tn k x = 3^(un k x) x + G` with `0 ≤ G ≤ 3^k − 2^k`.
* `pair_step`: the one-step update of a pair of records `Y = 3^d X + c` used throughout Sections 4 and 5 and in
  Appendix A.
-/

namespace Collatz

/-- Parity bit, as `0` or `1`. -/
def par (x : Int) : Nat := if x % 2 = 0 then 0 else 1

/-- One step of the (shortcut) Collatz map. -/
def T (x : Int) : Int := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `k` steps, the first step first. -/
def Tn : Nat → Int → Int
  | 0, x => x
  | k + 1, x => Tn k (T x)

/-- Number of odd inputs among the first `k` steps. -/
def un : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, x => par x + un k (T x)

theorem par_le (x : Int) : par x ≤ 1 := by unfold par; split <;> omega

theorem un_le (k : Nat) (x : Int) : un k x ≤ k := by
  induction k generalizing x with
  | zero => simp [un]
  | succ k ih => simp only [un]; have := par_le x; have := ih (T x); omega

/-- `2 T x = 3^b x + b` with `b` the parity. -/
theorem two_T (x : Int) : 2 * T x = 3 ^ par x * x + par x := by
  unfold T par
  split <;> simp <;> omega

theorem par_add_two_mul (x m : Int) : par (x + 2 * m) = par x := by
  unfold par
  have : (x + 2 * m) % 2 = x % 2 := by omega
  rw [this]

theorem T_add_two_mul (x m : Int) : T (x + 2 * m) = T x + 3 ^ par x * m := by
  unfold T par
  have h : (x + 2 * m) % 2 = x % 2 := by omega
  rw [h]
  split <;> simp <;> omega

/-- **The affine shift law** (equation (2) of the draft, second half). -/
theorem shift (k : Nat) : ∀ (x h : Int),
    Tn k (x + 2 ^ k * h) = Tn k x + 3 ^ un k x * h ∧ un k (x + 2 ^ k * h) = un k x := by
  induction k with
  | zero => intro x h; simp [Tn, un]
  | succ k ih =>
    intro x h
    have e : x + 2 ^ (k + 1) * h = x + 2 * (2 ^ k * h) := by rw [Int.pow_succ]; simp [Int.mul_comm, Int.mul_left_comm]
    have hT : T (x + 2 ^ (k + 1) * h) = T x + 2 ^ k * (3 ^ par x * h) := by
      rw [e, T_add_two_mul]; simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    have hp : par (x + 2 ^ (k + 1) * h) = par x := by rw [e, par_add_two_mul]
    obtain ⟨h1, h2⟩ := ih (T x) (3 ^ par x * h)
    refine ⟨?_, ?_⟩
    · simp only [Tn, un, hT, h1]
      rw [Int.pow_add, Int.mul_assoc, Int.mul_comm (3 ^ par x : Int) _]
      simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    · simp only [un, hT, h2, hp]

theorem Tn_shift (k : Nat) (x h : Int) : Tn k (x + 2 ^ k * h) = Tn k x + 3 ^ un k x * h := (shift k x h).1
theorem un_shift (k : Nat) (x h : Int) : un k (x + 2 ^ k * h) = un k x := (shift k x h).2

/-- **The affine form** (equation (2) of the draft, first half). -/
theorem affine_form (k : Nat) : ∀ x : Int, ∃ G : Int,
    2 ^ k * Tn k x = 3 ^ un k x * x + G ∧ 0 ≤ G ∧ G ≤ 3 ^ k - 2 ^ k := by
  induction k with
  | zero => intro x; exact ⟨0, by simp [Tn, un]⟩
  | succ k ih =>
    intro x
    obtain ⟨G, hG, h0, h1⟩ := ih (T x)
    have hu : un k (T x) ≤ k := un_le k (T x)
    have hpow : (3 : Int) ^ un k (T x) ≤ 3 ^ k := by
      have := Nat.pow_le_pow_right (show 0 < 3 by decide) hu
      exact_mod_cast this
    have hpos : (0 : Int) < 3 ^ un k (T x) := Int.pow_pos (by decide)
    have h2T := two_T x
    have hp := par_le x
    refine ⟨3 ^ un k (T x) * (par x : Int) + 2 * G, ?_, ?_, ?_⟩
    · simp only [Tn, un]
      have e1 : (2 : Int) ^ (k + 1) * Tn k (T x) = 2 * (2 ^ k * Tn k (T x)) := by grind
      have e2 : (3 : Int) ^ (par x + un k (T x)) = 3 ^ par x * 3 ^ un k (T x) := Int.pow_add _ _ _
      rw [e1, hG, e2]
      have e3 : 2 * (3 ^ un k (T x) * T x) = 3 ^ un k (T x) * (2 * T x) := by grind
      rw [Int.mul_add, e3, h2T]
      grind
    · have : (0 : Int) ≤ 3 ^ un k (T x) * (par x : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    · have : 3 ^ un k (T x) * (par x : Int) ≤ 3 ^ k := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h <;> simp [h] <;> omega
      rw [Int.pow_succ, Int.pow_succ]
      omega

/-- **One step of a pair of records.**  If `Y = 3^d X + c`, with parities `x` of `X` and `y` of `Y`, and the new gap
`d' = d + y − x` is not negative, then `T Y = 3^d' T X + c'` with `2c' = 3^y c + y − 3^d' x`. -/
theorem pair_step (X c : Int) (d d' x y : Nat) (hx : par X = x) (hy : par (3 ^ d * X + c) = y)
    (hd : y + d = d' + x) :
    2 * (T (3 ^ d * X + c) - 3 ^ d' * T X) = 3 ^ y * c + y - 3 ^ d' * x := by
  have hY := two_T (3 ^ d * X + c)
  have hX := two_T X
  rw [hx] at hX; rw [hy] at hY
  have e3 : (3 : Int) ^ y * 3 ^ d = 3 ^ d' * 3 ^ x := by rw [← Int.pow_add, ← Int.pow_add, hd]
  have k1 : 2 * (T (3 ^ d * X + c) - 3 ^ d' * T X) = 2 * T (3 ^ d * X + c) - 3 ^ d' * (2 * T X) := by grind
  have k2 : (3 : Int) ^ y * (3 ^ d * X + c) = 3 ^ d' * (3 ^ x * X) + 3 ^ y * c := by
    rw [Int.mul_add, ← Int.mul_assoc, e3, Int.mul_assoc]
  rw [k1, hY, hX, k2, Int.mul_add]
  omega

/-- The parity of `3^d X + c` is the parity of `X + c`. -/
theorem par_pow_mul_add (X c : Int) (d : Nat) : par (3 ^ d * X + c) = par (X + c) := by
  have : (3 ^ d * X + c) % 2 = (X + c) % 2 := by
    have h3 : (3 : Int) ^ d % 2 = 1 := by
      induction d with
      | zero => decide
      | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide
    rw [Int.add_emod, Int.mul_emod, h3, Int.one_mul, Int.emod_emod_of_dvd _ (by decide), ← Int.add_emod]
  unfold par; rw [this]

end Collatz
