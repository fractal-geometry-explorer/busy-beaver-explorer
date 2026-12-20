import CollatzLHard.Basic
import CollatzLHard.Fourier

/-!
# The parity function of Lemma 1

`pf t x = (−1)^(parity of T^t x)` on `ZMod (2^(t+1))`.  It is well defined there (`par_Tn_mod`), antiperiodic under
`x ↦ x + 2^t` (`pf_anti`), and if `x` and `x + c` meet with equal odd counts within `t` steps the two values agree
(`pf_eq_of_meet`).  So the square-mean change under a shift `c` is at most four times the fraction of residues whose
trajectories have not met (`shift_energy_le`), which is what estimate (1) bounds.  With `Fourier.lemma1_concentration`
this gives the Fourier claim of Lemma 1 from estimate (1) (`lemma1_fourier_claim`).
-/

namespace Collatz

theorem par_add_even' (z w : Int) (hw : w % 2 = 0) : par (z + w) = par z := by
  obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m := ⟨w / 2, by omega⟩
  exact par_add_two_mul z m

theorem three_pow_odd (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; rfl

/-- The parity after `t` steps depends only on the residue modulo `2^(t+1)`. -/
theorem par_Tn_mod (t : ℕ) (y k : ℤ) : par (Tn t (y + 2 ^ (t + 1) * k)) = par (Tn t y) := by
  rw [show y + 2 ^ (t + 1) * k = y + 2 ^ t * (2 * k) by ring, Tn_shift]
  apply par_add_even'
  rw [show (3 : ℤ) ^ un t y * (2 * k) = 2 * (3 ^ un t y * k) by ring]; omega

/-- Adding `2^t` flips the parity after `t` steps. -/
theorem par_Tn_flip (t : ℕ) (y : ℤ) : par (Tn t (y + 2 ^ t)) = 1 - par (Tn t y) := by
  have := Tn_shift t y 1
  rw [mul_one, mul_one] at this
  rw [this]
  have h3 := three_pow_odd (un t y)
  unfold par
  split_ifs <;> omega

theorem Tn_add (k : Nat) : ∀ (m : Nat) (x : Int), Tn (k + m) x = Tn k (Tn m x) := by
  intro m
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; rw [← Nat.add_assoc]; simp only [Tn]; exact ih (T x)

/-- Meeting with equal odd counts at time `s ≤ t` gives equal values at time `t`. -/
theorem Tn_eq_of_meet {s t : ℕ} (hst : s ≤ t) {x y : ℤ} (h : Tn s x = Tn s y) : Tn t x = Tn t y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [Nat.add_comm, Tn_add, Tn_add, h]

/-- The parity function on `ZMod (2^(t+1))`. -/
noncomputable def pf (t : ℕ) (x : ZMod (2 ^ (t + 1))) : ℂ := (-1) ^ par (Tn t (x.val : ℤ))

theorem val_cast_add (t : ℕ) (x : ZMod (2 ^ (t + 1))) (c : ℕ) :
    ∃ k : ℤ, (((x + c : ZMod (2 ^ (t + 1))).val : ℕ) : ℤ) = (x.val : ℤ) + c + 2 ^ (t + 1) * k := by
  refine ⟨-(((x.val + c) / 2 ^ (t + 1) : ℕ) : ℤ), ?_⟩
  have h1 : (x + c : ZMod (2 ^ (t + 1))).val = (x.val + c) % 2 ^ (t + 1) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [h1]
  have := Nat.mod_add_div (x.val + c) (2 ^ (t + 1))
  have h2 : (((x.val + c) % 2 ^ (t + 1) : ℕ) : ℤ) + (2 : ℤ) ^ (t + 1) * (((x.val + c) / 2 ^ (t + 1) : ℕ) : ℤ)
      = (x.val : ℤ) + c := by exact_mod_cast this
  linear_combination h2

theorem pf_shift (t : ℕ) (x : ZMod (2 ^ (t + 1))) (c : ℕ) :
    pf t (x + c) = (-1) ^ par (Tn t ((x.val : ℤ) + c)) := by
  obtain ⟨k, hk⟩ := val_cast_add t x c
  unfold pf; rw [hk, par_Tn_mod]

theorem norm_pf (t : ℕ) (x : ZMod (2 ^ (t + 1))) : ‖pf t x‖ = 1 := by
  simp [pf]

theorem pf_anti (t : ℕ) (x : ZMod (2 ^ (t + 1))) : pf t (x + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) = -pf t x := by
  rw [pf_shift]; push_cast; rw [par_Tn_flip]
  unfold pf
  have := par_le (Tn t (x.val : ℤ))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> rw [h] <;> norm_num

/-- `x` (an integer representative) and `x + c` meet with equal odd counts within `t` steps.  (Equal values at a
time `s` already make every later step equal; the odd counts are recorded for the record but not needed here.) -/
def Meets (t : ℕ) (x : ℤ) (c : ℕ) : Prop := ∃ s ≤ t, Tn s x = Tn s (x + c) ∧ un s x = un s (x + c)

/-- **The shift energy is at most four times the non-meeting fraction.** -/
theorem shift_energy_le (t : ℕ) (c : ℕ) [DecidablePred (fun x : ZMod (2 ^ (t + 1)) => Meets t x.val c)] :
    ((2 ^ (t + 1) : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (2 ^ (t + 1)), ‖pf t (x + c) - pf t x‖ ^ 2 ≤
      4 * (((Finset.univ.filter (fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c)).card : ℝ) /
        ((2 ^ (t + 1) : ℕ) : ℝ)) := by
  have hpt : ∀ x : ZMod (2 ^ (t + 1)), ‖pf t (x + c) - pf t x‖ ^ 2 ≤
      if Meets t x.val c then 0 else 4 := by
    intro x
    split_ifs with hm
    · obtain ⟨s, hs, he, -⟩ := hm
      rw [pf_shift, pf, Tn_eq_of_meet hs he]; simp
    · calc ‖pf t (x + c) - pf t x‖ ^ 2 ≤ (‖pf t (x + c)‖ + ‖pf t x‖) ^ 2 := by
            gcongr; exact norm_sub_le _ _
        _ = 4 := by rw [norm_pf, norm_pf]; norm_num
  have hsum : ∑ x : ZMod (2 ^ (t + 1)), ‖pf t (x + c) - pf t x‖ ^ 2 ≤
      4 * (Finset.univ.filter (fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c)).card := by
    calc _ ≤ ∑ x : ZMod (2 ^ (t + 1)), (if Meets t x.val c then (0 : ℝ) else 4) := Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
  have hN : (0 : ℝ) < ((2 ^ (t + 1) : ℕ) : ℝ) := by positivity
  rw [mul_div_assoc', inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum hN.le

/-- **The Fourier claim of Lemma 1, from estimate (1).**  Let `N = 2^(t+1)`.  If for every shift `c < Q` the fraction
of residues `x` whose trajectories from `x` and `x + c` have not met within `t` steps is at most `δ` (estimate (1)
gives `δ = C₀ √((1 + log(2 + Q))/(t + 1))`), and `N ≤ Q M`, then the parity function has Fourier mass at least
`1 − 4δ` on odd frequencies of absolute value at most `M`.  The draft takes `Q = w^18`, `M = N/w^16`, `4δ ≤ 0.01`. -/
theorem lemma1_fourier_claim (t Q M : ℕ) (hQ : 0 < Q) (hQM : 2 ^ (t + 1) ≤ Q * M) (δ : ℝ)
    [∀ c, DecidablePred (fun x : ZMod (2 ^ (t + 1)) => Meets t x.val c)]
    (hδ : ∀ c < Q, ((Finset.univ.filter (fun x : ZMod (2 ^ (t + 1)) => ¬ Meets t x.val c)).card : ℝ) /
        ((2 ^ (t + 1) : ℕ) : ℝ) ≤ δ) :
    1 - 4 * δ ≤ ∑ h ∈ Finset.univ.filter
      (fun h : ZMod (2 ^ (t + 1)) => h.valMinAbs.natAbs ≤ M ∧ Odd h.valMinAbs), ‖fhat (pf t) h‖ ^ 2 := by
  apply lemma1_concentration (M' := 2 ^ t) (by ring) (pf t) (norm_pf t) (pf_anti t) Q M hQ hQM (4 * δ)
  intro c hc
  exact (shift_energy_le t c).trans (by linarith [hδ c hc])

end Collatz
