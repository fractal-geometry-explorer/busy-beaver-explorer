import CollatzLHard.Occupation
import CollatzLHard.Valuation
import CollatzLHard.Conditional

/-!
# The exponent difference of two records as a chain

Two records `B₁ + 3^(A₁) V` and `B₂ + 3^(A₂) V` driven by the fair bits of `V`.  One bit `β` moves the pair to
`(T(B₁ + 3^(A₁) β), A₁ + parity, …)` (`pstep`), and `pstate_succ` checks that this is the record after one step of the
actual trajectory.  The statistic is `D = A₁ − A₂`; the parities disagree at the next step exactly when `B₁ − B₂` is
odd, whatever the bit (both slopes are odd), and then the bit chooses which record is odd.

`wait_le`: **the waiting-time bound.**  If `2^κ` exactly divides `3^(A₁) − 3^(A₂)` (`κ ≥ 1`), the expected number of
steps up to and including the next disagreement is at most `κ + 2`.  (Each common step halves `B₁ − B₂ + c₁ V` up to an
odd factor; once the constant has valuation at least `κ`, each further step ends the wait with probability 1/2.)
`exists_exact_val`: `κ ≤ 2 + log₂ |A₁ − A₂|`, from the valuation of `3^d − 1`.
-/

namespace Collatz

open Finset

/-- A pair of records. -/
@[ext] structure PS where
  B1 : ℤ
  A1 : ℕ
  B2 : ℤ
  A2 : ℕ

/-- One fair bit. -/
def pstep (σ : PS) (β : ℤ) : PS :=
  ⟨T (σ.B1 + 3 ^ σ.A1 * β), σ.A1 + par (σ.B1 + 3 ^ σ.A1 * β), T (σ.B2 + 3 ^ σ.A2 * β),
    σ.A2 + par (σ.B2 + 3 ^ σ.A2 * β)⟩

/-- The pair after `n` steps of the trajectory of `V = h`. -/
def pstate (n : ℕ) (σ : PS) (h : ℤ) : PS :=
  ⟨Tn n (σ.B1 + 3 ^ σ.A1 * h), σ.A1 + un n (σ.B1 + 3 ^ σ.A1 * h), Tn n (σ.B2 + 3 ^ σ.A2 * h),
    σ.A2 + un n (σ.B2 + 3 ^ σ.A2 * h)⟩

/-- The exponent difference. -/
def pD (σ : PS) : ℤ := (σ.A1 : ℤ) - σ.A2

/-- The parities disagree at the next step. -/
def pdis (σ : PS) : Prop := par σ.B1 ≠ par σ.B2

instance : DecidablePred pdis := fun σ => by unfold pdis; infer_instance

theorem record_succ (n : ℕ) (B : ℤ) (A : ℕ) (β r : ℤ) :
    Tn (n + 1) (B + 3 ^ A * (β + 2 * r)) =
      Tn n (T (B + 3 ^ A * β) + 3 ^ (A + par (B + 3 ^ A * β)) * r) ∧
    A + un (n + 1) (B + 3 ^ A * (β + 2 * r)) =
      (A + par (B + 3 ^ A * β)) + un n (T (B + 3 ^ A * β) + 3 ^ (A + par (B + 3 ^ A * β)) * r) := by
  have e : B + 3 ^ A * (β + 2 * r) = (B + 3 ^ A * β) + 2 * (3 ^ A * r) := by ring
  have hT : T (B + 3 ^ A * (β + 2 * r)) = T (B + 3 ^ A * β) + 3 ^ (A + par (B + 3 ^ A * β)) * r := by
    rw [e, T_add_two_mul, pow_add]; ring
  have hp : par (B + 3 ^ A * (β + 2 * r)) = par (B + 3 ^ A * β) := by rw [e, par_add_two_mul]
  refine ⟨by simp only [Tn, hT], ?_⟩
  simp only [un, hT, hp]; ring

theorem pstate_succ (n : ℕ) (σ : PS) (β r : ℤ) : pstate (n + 1) σ (β + 2 * r) = pstate n (pstep σ β) r := by
  obtain ⟨h1, h2⟩ := record_succ n σ.B1 σ.A1 β r
  obtain ⟨h3, h4⟩ := record_succ n σ.B2 σ.A2 β r
  simp only [pstate, pstep, PS.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

/-- **The recursion computes probabilities over `V`.** -/
theorem pr_eq_count (Q : PS → Prop) [DecidablePred Q] :
    ∀ n σ, pr pstep Q n σ = (∑ h ∈ range (2 ^ n), if Q (pstate n σ h) then (1 : ℝ) else 0) / 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro σ
    have : pstate 0 σ ((0 : ℕ) : ℤ) = σ := by simp [pstate, Tn, un]
    simp only [pr, pow_zero, sum_range_one, div_one, this]
  | succ n ih =>
    intro σ
    rw [pr, ih, ih, pow_succ', sum_range_mul_split]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat]
    have e : ∀ (β : ℕ) (r : ℕ), pstate (n + 1) σ (((β : ℕ) : ℤ) + 2 * (r : ℤ)) = pstate n (pstep σ β) r :=
      fun β r => pstate_succ n σ β r
    have e0 := e 0; have e1 := e 1
    simp only [Nat.cast_zero, Nat.cast_one] at e0 e1
    simp only [zero_add] at e0
    simp only [e0, e1, sum_add_distrib]
    field_simp
    ring

/-! ## Moves of `D` -/

theorem par_add_odd' (z o : ℤ) (ho : o % 2 = 1) : par (z + o) = 1 - par z := by
  unfold par; split_ifs <;> omega

theorem three_pow_mod2 (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; rfl

theorem par_bit (B : ℤ) (A : ℕ) : par (B + 3 ^ A * 0) = par B ∧ par (B + 3 ^ A * 1) = 1 - par B := by
  refine ⟨by simp, ?_⟩
  rw [mul_one]; exact par_add_odd' B _ (three_pow_mod2 A)

theorem pD_step (σ : PS) (β : ℤ) :
    pD (pstep σ β) = pD σ + par (σ.B1 + 3 ^ σ.A1 * β) - par (σ.B2 + 3 ^ σ.A2 * β) := by
  simp only [pD, pstep]; push_cast; ring

theorem pdis_moves (σ : PS) (h : pdis σ) :
    (pD (pstep σ 0) = pD σ + 1 ∧ pD (pstep σ 1) = pD σ - 1) ∨
      (pD (pstep σ 0) = pD σ - 1 ∧ pD (pstep σ 1) = pD σ + 1) := by
  simp only [pD_step]
  obtain ⟨a0, a1⟩ := par_bit σ.B1 σ.A1
  obtain ⟨b0, b1⟩ := par_bit σ.B2 σ.A2
  rw [a0, a1, b0, b1]
  unfold pdis at h
  have := par_le σ.B1; have := par_le σ.B2
  have : par σ.B1 = 0 ∨ par σ.B1 = 1 := by omega
  rcases this with h1 | h1 <;> [right; left] <;>
    · have : par σ.B2 = 1 - par σ.B1 := by omega
      rw [this, h1]; push_cast; constructor <;> ring

theorem par_same (σ : PS) (h : ¬ pdis σ) (β : ℤ) :
    par (σ.B1 + 3 ^ σ.A1 * β) = par (σ.B2 + 3 ^ σ.A2 * β) := by
  unfold pdis at h; push Not at h
  unfold par at h ⊢
  have h1 := three_pow_mod2 σ.A1; have h2 := three_pow_mod2 σ.A2
  have : (σ.B1 + 3 ^ σ.A1 * β) % 2 = (σ.B2 + 3 ^ σ.A2 * β) % 2 := by
    rw [Int.add_emod, Int.mul_emod, h1, Int.add_emod σ.B2, Int.mul_emod (3 ^ σ.A2), h2]
    split_ifs at h <;> omega
  rw [this]

theorem pagree (σ : PS) (h : ¬ pdis σ) (β : ℤ) : pD (pstep σ β) = pD σ := by
  rw [pD_step, par_same σ h β]; ring

theorem pD_step_near (σ : PS) (β : ℤ) : pD σ - 1 ≤ pD (pstep σ β) ∧ pD (pstep σ β) ≤ pD σ + 1 := by
  rw [pD_step]
  have := par_le (σ.B1 + 3 ^ σ.A1 * β); have := par_le (σ.B2 + 3 ^ σ.A2 * β)
  constructor <;> omega

/-! ## Exact divisibility -/

/-- `2^j` divides `x` exactly. -/
def Ex (j : ℕ) (x : ℤ) : Prop := 2 ^ j ∣ x ∧ ¬ (2 : ℤ) ^ (j + 1) ∣ x

theorem coprime_two_three (a p : ℕ) : IsCoprime ((2 : ℤ) ^ a) (3 ^ p) :=
  IsCoprime.pow ⟨-1, 1, by norm_num⟩

theorem dvd_of_dvd_three_mul {a p : ℕ} {x : ℤ} (h : (2 : ℤ) ^ a ∣ 3 ^ p * x) : (2 : ℤ) ^ a ∣ x :=
  (coprime_two_three a p).dvd_of_dvd_mul_left h

theorem halve_dvd {k p : ℕ} {x y : ℤ} (e : 2 * y = 3 ^ p * x) (h : (2 : ℤ) ^ (k + 1) ∣ x) : (2 : ℤ) ^ k ∣ y := by
  have : (2 : ℤ) ^ (k + 1) ∣ 2 * y := e ▸ dvd_mul_of_dvd_right h _
  rw [pow_succ, mul_comm] at this
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp this

theorem halve_exact {j p : ℕ} {x y : ℤ} (e : 2 * y = 3 ^ p * x) (h : Ex (j + 1) x) : Ex j y := by
  refine ⟨halve_dvd e h.1, fun hy => h.2 ?_⟩
  have : (2 : ℤ) ^ (j + 2) ∣ 3 ^ p * x := by
    rw [← e, pow_succ, mul_comm]; exact mul_dvd_mul_left 2 hy
  exact dvd_of_dvd_three_mul this

theorem Ex_add_of_dvd {j : ℕ} {x c : ℤ} (hx : Ex j x) (hc : (2 : ℤ) ^ (j + 1) ∣ c) : Ex j (x + c) := by
  refine ⟨dvd_add hx.1 ((pow_dvd_pow 2 (Nat.le_succ j)).trans hc), fun h => hx.2 ?_⟩
  have := dvd_sub h hc; rwa [add_sub_cancel_right] at this

theorem Ex_add_Ex {k : ℕ} {x c : ℤ} (hx : Ex k x) (hc : Ex k c) : (2 : ℤ) ^ (k + 1) ∣ x + c := by
  obtain ⟨⟨a, ha⟩, hx2⟩ := hx
  obtain ⟨⟨b, hb⟩, hc2⟩ := hc
  have hao : a % 2 = 1 := by
    by_contra h0; apply hx2; refine ⟨a / 2, ?_⟩; rw [ha, pow_succ, mul_assoc]; congr 1; omega
  have hbo : b % 2 = 1 := by
    by_contra h0; apply hc2; refine ⟨b / 2, ?_⟩; rw [hb, pow_succ, mul_assoc]; congr 1; omega
  exact ⟨(a + b) / 2, by rw [ha, hb, pow_succ, mul_assoc, ← mul_add]; congr 1; omega⟩

theorem Ex_three_mul {k p : ℕ} {c : ℤ} (hc : Ex k c) : Ex k (3 ^ p * c) :=
  ⟨dvd_mul_of_dvd_right hc.1 _, fun h => hc.2 (dvd_of_dvd_three_mul h)⟩

theorem Ex_neg {k : ℕ} {c : ℤ} (hc : Ex k c) : Ex k (-c) :=
  ⟨(dvd_neg).mpr hc.1, fun h => hc.2 ((dvd_neg).mp h)⟩

/-! ## The waiting time -/

/-- `2 (B₁' − B₂') = 3^p (B₁ − B₂ + (3^(A₁) − 3^(A₂)) β)` after a common step. -/
theorem c0_step (σ : PS) (h : ¬ pdis σ) (β : ℤ) :
    2 * ((pstep σ β).B1 - (pstep σ β).B2) =
      3 ^ par (σ.B1 + 3 ^ σ.A1 * β) * ((σ.B1 - σ.B2) + ((3 : ℤ) ^ σ.A1 - 3 ^ σ.A2) * β) := by
  simp only [pstep]
  have h1 := two_T (σ.B1 + 3 ^ σ.A1 * β)
  have h2 := two_T (σ.B2 + 3 ^ σ.A2 * β)
  rw [← par_same σ h β] at h2
  linear_combination h1 - h2

theorem c1_step (σ : PS) (h : ¬ pdis σ) (β : ℤ) :
    (3 : ℤ) ^ (pstep σ β).A1 - 3 ^ (pstep σ β).A2 = 3 ^ par (σ.B1 + 3 ^ σ.A1 * β) * (3 ^ σ.A1 - 3 ^ σ.A2) := by
  simp only [pstep]; rw [← par_same σ h β, pow_add, pow_add]; ring

theorem pdis_iff (σ : PS) : pdis σ ↔ (σ.B1 - σ.B2) % 2 = 1 := by
  unfold pdis par; split_ifs <;> omega

theorem wait_le_aux : ∀ n (σ : PS) (κ : ℕ), Ex κ ((3 : ℤ) ^ σ.A1 - 3 ^ σ.A2) → 1 ≤ κ →
    (∀ j < κ, Ex j (σ.B1 - σ.B2) → wait pstep pdis n σ ≤ j + 1) ∧
    ((2 : ℤ) ^ κ ∣ σ.B1 - σ.B2 → wait pstep pdis n σ ≤ κ + 2) := by
  intro n
  induction n with
  | zero => intro σ κ _ _; simp only [wait]; constructor <;> intros <;> positivity
  | succ n ih =>
    intro σ κ hc1 hκ
    -- facts about a common step
    have succ_c1 : ∀ β, ¬ pdis σ → Ex κ ((3 : ℤ) ^ (pstep σ β).A1 - 3 ^ (pstep σ β).A2) := by
      intro β hd; rw [c1_step σ hd β]; exact Ex_three_mul hc1
    have wexp : ¬ pdis σ → wait pstep pdis (n + 1) σ =
        1 + (wait pstep pdis n (pstep σ 0) + wait pstep pdis n (pstep σ 1)) / 2 := by
      intro hd; simp [wait, hd]
    constructor
    · intro j hj hx
      rcases j with _ | j
      · have : pdis σ := by
          rw [pdis_iff]; have := hx.2; simp only [zero_add, pow_one] at this; omega
        simp [wait, this]
      · have hd : ¬ pdis σ := by
          rw [pdis_iff]; have := hx.1; simp only [pow_succ] at this
          have : (2 : ℤ) ∣ σ.B1 - σ.B2 := (dvd_mul_left 2 _).trans this; omega
        have hs : ∀ β ∈ ({0, 1} : Set ℤ), wait pstep pdis n (pstep σ β) ≤ j + 1 := by
          intro β hβ
          have hx' : Ex (j + 1) ((σ.B1 - σ.B2) + ((3 : ℤ) ^ σ.A1 - 3 ^ σ.A2) * β) := by
            rcases hβ with rfl | rfl
            · simpa using hx
            · rw [mul_one]; exact Ex_add_of_dvd hx ((pow_dvd_pow 2 (by omega)).trans hc1.1)
          exact (ih (pstep σ β) κ (succ_c1 β hd) hκ).1 j (by omega) (halve_exact (c0_step σ hd β) hx')
        have h0 := hs 0 (by simp); have h1 := hs 1 (by simp)
        rw [wexp hd]; push_cast; linarith
    · intro hx
      have hd : ¬ pdis σ := by
        rw [pdis_iff]
        have : (2 : ℤ) ∣ σ.B1 - σ.B2 := (dvd_pow_self 2 (by omega)).trans hx; omega
      obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
      have IHa := fun β => (ih (pstep σ β) (κ' + 1) (succ_c1 β hd) hκ).1
      have IHb := fun β => (ih (pstep σ β) (κ' + 1) (succ_c1 β hd) hκ).2
      have e0 := c0_step σ hd 0
      have e1 := c0_step σ hd 1
      simp only [mul_zero, add_zero, mul_one] at e0 e1
      by_cases h2 : (2 : ℤ) ^ (κ' + 1 + 1) ∣ σ.B1 - σ.B2
      · have w0 := IHb 0 (halve_dvd e0 h2)
        have w1 := IHa 1 κ' (by omega) (halve_exact e1 (by
          rw [add_comm (σ.B1 - σ.B2)]; exact Ex_add_of_dvd hc1 h2))
        rw [wexp hd]; push_cast at w0 w1 ⊢; linarith
      · have hex : Ex (κ' + 1) (σ.B1 - σ.B2) := ⟨hx, h2⟩
        have w0 := IHa 0 κ' (by omega) (halve_exact e0 hex)
        have w1 := IHb 1 (halve_dvd e1 (Ex_add_Ex hex hc1))
        rw [wexp hd]; push_cast at w0 w1 ⊢; linarith

/-- **The waiting-time bound.** -/
theorem wait_le (n : ℕ) (σ : PS) (κ : ℕ) (hc1 : Ex κ ((3 : ℤ) ^ σ.A1 - 3 ^ σ.A2)) (hκ : 1 ≤ κ) :
    wait pstep pdis n σ ≤ κ + 2 := by
  obtain ⟨ha, hb⟩ := wait_le_aux n σ κ hc1 hκ
  by_cases h : (2 : ℤ) ^ κ ∣ σ.B1 - σ.B2
  · exact hb h
  · have hex : ∃ j, ¬ (2 : ℤ) ^ (j + 1) ∣ σ.B1 - σ.B2 := ⟨κ - 1, by rwa [Nat.sub_add_cancel hκ]⟩
    classical
    set j := Nat.find hex
    have hj : ¬ (2 : ℤ) ^ (j + 1) ∣ σ.B1 - σ.B2 := Nat.find_spec hex
    have hjk : j < κ := by
      have := Nat.find_min' hex (show ¬ (2 : ℤ) ^ ((κ - 1) + 1) ∣ σ.B1 - σ.B2 by rwa [Nat.sub_add_cancel hκ])
      omega
    have hdj : (2 : ℤ) ^ j ∣ σ.B1 - σ.B2 := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]; simp
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this; rwa [Nat.sub_add_cancel hpos] at this
    have := ha j hjk ⟨hdj, hj⟩
    have : (j : ℝ) + 1 ≤ κ + 2 := by
      have : (j : ℝ) < κ := by exact_mod_cast hjk
      linarith
    linarith

end Collatz
