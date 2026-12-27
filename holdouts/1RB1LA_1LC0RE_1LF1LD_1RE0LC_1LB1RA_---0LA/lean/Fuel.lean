import Reset
import TM.FuelRun

/-!
# Phase 3 lasts for more than 10^101 steps of the map

After 585 terms of the orbit the machine is at the start of phase 3, `S_3(6, c)` with `c > 2.31 * 10^101`.  A step takes 2
off the countdown `c` and multiplies `x` by at least 3/2, and only `c < 2` can halt (`TM.FuelRun`).
-/

namespace H130861

open TM

/-- `S_t(x, c)` with `x ≥ 3` is on the run from blank tape. -/
def On (s : Nat × Nat × Bool) : Prop := 3 ≤ s.1 ∧ ∃ n, steps n init = some (Ph s.1 s.2.1 s.2.2)

theorem on_step (s : Nat × Nat × Bool) (h : On s) (hf : 2 ≤ s.2.1) :
    ∃ s', On s' ∧ s.2.1 ≤ s'.2.1 + 2 ∧ 3 * (s.1 - 2) ≤ 2 * (s'.1 - 2) := by
  obtain ⟨x, c, six⟩ := s
  obtain ⟨hx, n, hn⟩ := h
  simp only at hf hx hn
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  obtain ⟨m, -, hm⟩ : Reaches1 (Ph x (c + 2) six) (Ph (3 * x / 2 + 7) c six) := next_spec x (c + 2) six (by omega)
  exact ⟨(3 * x / 2 + 7, c, six), ⟨by simp only; omega, _, steps_seq H130861.trans hn hm⟩, by simp only; omega,
    by simp only; omega⟩

theorem on_time (s : Nat × Nat × Bool) (h : On s) : ∃ c, steps (s.1 - 2) init = some c := by
  obtain ⟨hx, n, hn⟩ := h
  refine FuelRun.time_right hn (i := s.1 - 2) ?_
  exact PairBlocks.rep_one _ s.1 (s.1 - 2 + 1) (by omega)

def good : Option (Nat × Nat × Bool) → Bool
  | some (x, c, _) => decide (3 ≤ x) && decide (231 * 10 ^ 99 ≤ c)
  | none => false

theorem good_585 : good (orbit 585) = true := by decide +kernel

/-- **No halt in the first `2^(67 * 10^99)` steps** (kernel). -/
theorem no_halt_fuel : ∃ c, steps (2 ^ (67 * 10 ^ 99)) init = some c := by
  have hg := good_585
  cases hc : orbit 585 with
  | none => rw [hc] at hg; cases hg
  | some s =>
    obtain ⟨x, c, six⟩ := s
    rw [hc] at hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨h₁, h₂⟩ := hg
    obtain ⟨n, -, hn⟩ := orbit_run 585 _ _ _ hc
    exact FuelRun.burn_steps (tr := H130861.trans) (q₀ := St.A) (R := On) (size := fun s => s.1 - 2)
      (fuel := fun s => s.2.1) (d := 2) (p := 3) (q := 2) (a := 7) (b := 12) (s := (x, c, six)) on_step on_time
      (by decide) (by decide) ⟨h₁, n, hn⟩ (Nat.le_sub_of_add_le h₁)
      _ (96 * 10 ^ 98) (Nat.le_trans (by decide +kernel) h₂) (by decide +kernel)

#print axioms no_halt_fuel

end H130861
