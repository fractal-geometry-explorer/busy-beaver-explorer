import Macro
import TM.FuelRun

/-!
# The fourth round lasts for more than 10^22 rounds of the map

After 138 rounds the machine is at `D(0, 0, z)` with fuel `z = 22205951667644132025548`.  A round costs at most two
units of fuel, only a round with less than two can halt or reset, and `u = k + 2` grows by at least 3/2 in each
(`TM.FuelRun`).
-/

namespace H48709

open TM

/-- `D(k, 0, z)` is on the run from blank tape. -/
def On (s : Nat × Nat) : Prop := ∃ n, steps n init = some (Dc s.1 0 s.2)

theorem on_step (s : Nat × Nat) (h : On s) (hf : 2 ≤ s.2) :
    ∃ s', On s' ∧ s.2 ≤ s'.2 + 2 ∧ 3 * (s.1 + 2) ≤ 2 * (s'.1 + 2) := by
  obtain ⟨k, z⟩ := s
  obtain ⟨n, hn⟩ := h
  simp only at hf hn
  have key : ∃ s' : Nat × Nat, next k z = some s' ∧ z ≤ s'.2 + 2 ∧ 3 * (k + 2) ≤ 2 * (s'.1 + 2) := by
    unfold next
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact ⟨(3 * (k / 2) + 1, z - 1), by simp [hk, show z ≠ 0 by omega], by simp only; omega, by simp only; omega⟩
    · exact ⟨(3 * (k / 2) + 4, z - 2), by simp [hk, show z ≠ 0 by omega, show z ≠ 1 by omega], by simp only; omega,
        by simp only; omega⟩
  obtain ⟨⟨k', z'⟩, h₁, h₂, h₃⟩ := key
  obtain ⟨m, -, hm⟩ := (round k z).1 k' z' h₁
  exact ⟨(k', z'), ⟨_, steps_seq trans hn hm⟩, h₂, h₃⟩

theorem rep_tf_even (s : Tape) : ∀ n i, i < n → rep n [true, false] s (2 * i) = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    match i with
    | 0 => rfl
    | i + 1 => exact ih i (by omega)

theorem on_time (s : Nat × Nat) (h : On s) : ∃ c, steps (s.1 + 2) init = some c := by
  obtain ⟨k, z⟩ := s
  obtain ⟨n, hn⟩ := h
  match k with
  | 0 => exact TM.steps_le trans (a := 2) (b := 134) start'
  | 1 => exact TM.steps_le trans (a := 3) (b := 133) start'
  | k + 2 =>
    have h₁ : (Dc (k + 2) 0 z).l (2 * (k + 2)) = true := rep_tf_even _ _ _ (by omega)
    obtain ⟨c, hc⟩ := FuelRun.time_left hn h₁
    rw [show 2 * (k + 2) = k + 2 + 2 + k by omega] at hc
    exact TM.steps_le trans hc

theorem orbit_138 : orbit 138 = some (0, 22205951667644132025548) := by decide +kernel

/-- **No halt in the first `2^6400000000000000000000` steps**, more than `10^(1.9 * 10^21)` (kernel). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ 6400000000000000000000) init = some c := by
  obtain ⟨n, -, hn⟩ := orbit_run 138 _ _ orbit_138
  exact FuelRun.burn_steps (tr := trans) (q₀ := St.A) (R := On) (size := fun s => s.1 + 2) (fuel := fun s => s.2)
    (d := 2) (p := 3) (q := 2) (a := 7) (b := 12) (s := (0, 22205951667644132025548)) on_step on_time (by decide) (by decide) ⟨n, hn⟩ (by decide)
    _ 925247986151838834397 (by decide +kernel) (by decide +kernel)

#print axioms no_halt_fuel

end H48709
