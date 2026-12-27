import Map
import TM.FuelRun

/-!
# The third cycle lasts for more than 10^2901 phases

At phase 6,819 the machine is at `P M 5` with a stack of `M > 8.28 * 10^2901` copies of `1011`.  A phase uses up at most two
of them and multiplies the block by at least 8/3, and only a stack below 2 can halt (`TM.FuelRun`).
-/

namespace H166535

open TM

/-- The phase start `P m n` with `n ≥ 5` is on the run from blank tape. -/
def On (s : Nat × Nat) : Prop := 5 ≤ s.2 ∧ ∃ t, steps t init = some (P s.1 s.2)

theorem on_step (s : Nat × Nat) (h : On s) (hf : 2 ≤ s.1) :
    ∃ s', On s' ∧ s.1 ≤ s'.1 + 2 ∧ 8 * s.2 ≤ 3 * s'.2 := by
  obtain ⟨m, n⟩ := s
  obtain ⟨hn, t, ht⟩ := h
  simp only at hf hn ht
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have key : ∃ s' : Nat × Nat, Reach (P (m + 2) n) (P s'.1 s'.2) ∧ 5 ≤ s'.2 ∧ m + 2 ≤ s'.1 + 2 ∧ 8 * n ≤ 3 * s'.2 := by
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 3 ∨ n = 3 * k + 4 ∨ n = 3 * k + 5 := ⟨(n - 3) / 3, by omega⟩
    rcases hk with rfl | rfl | rfl
    · exact ⟨(m + 1, 8 * k + 19), phase_r0 (m + 1) k, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · exact ⟨(m, 8 * k + 29), phase_r1 m k, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · exact ⟨(m, 8 * k + 35), phase_r2 m k, by simp only; omega, by simp only; omega, by simp only; omega⟩
  obtain ⟨s', ⟨u, -, hu⟩, h₁, h₂, h₃⟩ := key
  exact ⟨s', ⟨h₁, _, steps_seq trans ht hu⟩, h₂, h₃⟩

theorem on_time (s : Nat × Nat) (h : On s) : ∃ c, steps s.2 init = some c := by
  obtain ⟨m, n⟩ := s
  obtain ⟨hn, t, ht⟩ := h
  simp only at hn
  have h₁ : (P m n).l (n - 1 + 6) = true := PairBlocks.rep_one _ n (n - 1) (by omega)
  obtain ⟨c, hc⟩ := FuelRun.time_left ht h₁
  rw [show n - 1 + 6 = n + 5 by omega] at hc
  exact TM.steps_le trans hc

def good : Option (Nat × Nat) → Bool
  | some (m, n) => decide (n = 5) && decide (8280 * 10 ^ 2898 ≤ m)
  | none => false

set_option maxRecDepth 100000 in
theorem good_6819 : good (orbit 6819) = true := by decide +kernel

/-- **No halt in the first `2^(58 * 10^2900)` steps** (kernel). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (58 * 10 ^ 2900)) init = some c := by
  have hg := good_6819
  cases hc : orbit 6819 with
  | none => rw [hc] at hg; cases hg
  | some s =>
    obtain ⟨m, n⟩ := s
    rw [hc] at hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨h₁, h₂⟩ := hg
    obtain ⟨t, -, ht⟩ := orbit_reach 6819 _ _ hc
    exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := On) (size := fun s => s.2) (fuel := fun s => s.1)
      (d := 2) (p := 8) (q := 3) (a := 24) (b := 17) (s := (m, n)) on_step on_time
      (by decide) (by decide) ⟨by simp only [h₁]; omega, t, ht⟩ (by simp only [h₁]; omega)
      _ (242 * 10 ^ 2898) (Nat.le_trans (by decide +kernel) h₂) (by decide +kernel)

#print axioms no_halt_fuel

end H166535
