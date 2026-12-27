import Macro
import TM.FuelRun

/-!
# The fourth epoch lasts for more than 10^39990 phases

The third epoch ends with a new wall of `A > 5.2 * 10^39990` ones (`native_decide`, 227,097 phases).  The wall loses one
cell per phase and the machine can only halt when it is gone; meanwhile `K + 1` grows by at least 3/2 per phase
(`TM.FuelRun`).
-/

namespace H155226

open TM

/-- The phase start `(a, K, j)` is on the run from blank tape. -/
def On (M : MC) : Prop := ∃ n, steps n init = some (enc M)

theorem on_step (M : MC) (h : On M) (hf : 1 ≤ M.a) :
    ∃ M', On M' ∧ M.a ≤ M'.a + 1 ∧ 3 * (M.K + 1) ≤ 2 * (M'.K + 1) := by
  obtain ⟨a, K, j⟩ := M
  obtain ⟨n, hn⟩ := h
  simp only at hf
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have key : ∃ M', mstep ⟨a + 1, K, j⟩ = some M' ∧ a + 1 ≤ M'.a + 1 ∧ 3 * (K + 1) ≤ 2 * (M'.K + 1) := by
    unfold mstep
    by_cases hK : K % 2 = 0
    · exact ⟨⟨a, j + 3 * (K / 2) + 1, 0⟩, by simp [hK], by simp only; omega, by simp only; omega⟩
    · exact ⟨⟨a, j + 3 * (K / 2) + 3, 1⟩, by simp [hK], by simp only; omega, by simp only; omega⟩
  obtain ⟨M', h₁, h₂, h₃⟩ := key
  obtain ⟨m, -, hm⟩ := mstep_sound _ _ h₁
  exact ⟨M', ⟨_, steps_seq trans hn hm⟩, h₂, h₃⟩

theorem rep_ft_odd (s : Tape) : ∀ n i, i < n → rep n [false, true] s (2 * i + 1) = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    match i with
    | 0 => rfl
    | i + 1 => exact ih i (by omega)

theorem on_time (M : MC) (h : On M) : ∃ c, steps (M.K + 1) init = some c := by
  obtain ⟨a, K, j⟩ := M
  obtain ⟨n, hn⟩ := h
  match K with
  | 0 => exact TM.steps_le trans (a := 1) (b := 17) init_M0
  | K + 1 =>
    have h₁ : (enc ⟨a, K + 1, j⟩).l (2 * j + (2 * K + 1) + 1) = true := by
      show rep j [true, true] _ (2 * j + (2 * K + 1)) = true
      rw [rep_tt, PairBlocks.rep_one_after]
      exact rep_ft_odd _ (K + 1) K (by omega)
    obtain ⟨c, hc⟩ := FuelRun.time_left hn h₁
    show ∃ c, steps (K + 1 + 1) init = some c
    rw [show 2 * j + (2 * K + 1) + 1 = K + 1 + 1 + (2 * j + K) by omega] at hc
    exact TM.steps_le trans hc

theorem on_epochs : ∀ i A, epochs i = some A → On ⟨A, 0, 1⟩ := by
  intro i
  induction i with
  | zero => intro A h; cases h; exact ⟨18, init_M0⟩
  | succ i ih =>
    intro A h
    unfold epochs at h ih
    simp only [orbit] at h
    cases ho : orbit nextWall i 3 with
    | none => rw [ho] at h; cases h
    | some A₀ =>
      rw [ho] at h
      obtain ⟨n, hn⟩ := ih A₀ ho
      obtain ⟨m, -, hm⟩ := epoch_sound A₀ A h
      exact ⟨_, steps_seq trans hn hm⟩

def good : Option Nat → Bool
  | some A => decide (520 * 10 ^ 39988 ≤ A)
  | none => false

theorem good_epoch : good (epochs 3) = true := by native_decide

/-- **No halt in the first `2^(3 * 10^39990)` steps** (`native_decide` for the first three epochs, kernel for the rest). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (3 * 10 ^ 39990)) init = some c := by
  have hg := good_epoch
  cases hc : epochs 3 with
  | none => rw [hc] at hg; cases hg
  | some A =>
    rw [hc] at hg
    simp only [good, decide_eq_true_eq] at hg
    exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := On) (size := fun M => M.K + 1) (fuel := fun M => M.a)
      (d := 1) (p := 3) (q := 2) (a := 7) (b := 12) (s := ⟨A, 0, 1⟩) on_step on_time (by decide) (by decide)
      (on_epochs 3 A hc) (by simp)
      _ (43 * 10 ^ 39988) (Nat.le_trans (by decide +kernel) hg) (by decide +kernel)

#print axioms no_halt_fuel

end H155226
