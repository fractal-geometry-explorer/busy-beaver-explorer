import Steps
import TM.DigitRun

/-!
# 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD: many terms of the sequence at once

The machine halts iff `D ↦ D + 3a + v`, `D = 2^v (2a + 1)`, from 6 reaches a power of two (`halts_iff_pow2`).
`TM.DigitRun` makes a long run of terms by halving, on the last digits only.

* `run_of_far`: if such a run reaches a term with more than `E + 1` binary digits, the machine does not halt in the first
  `2^E` steps.
* `no_halt_far` (`native_decide`): one such run.  `FarLong.lean` makes a much longer one.
-/

namespace H101957

open TM TM.DigitRun

/-- `D` is the term `k`, and no term before it is a power of two. -/
def At (k D : Nat) : Prop := Fit k = D ∧ ∀ i < k, odd (Fit i) ≠ 1

theorem odd_eq (v a : Nat) : v2 (2 ^ v * (2 * a + 1)) = v ∧ odd (2 ^ v * (2 * a + 1)) = 2 * a + 1 := by
  have hp : 0 < 2 ^ v := Nat.pow_pos (by decide)
  obtain ⟨h₁, h₂⟩ := odd_spec (2 ^ v * (2 * a + 1)) (Nat.ne_of_gt (Nat.mul_pos hp (by omega)))
  generalize v2 (2 ^ v * (2 * a + 1)) = w at h₁
  generalize odd (2 ^ v * (2 * a + 1)) = E at h₁ h₂
  have key : ∀ x y m n : Nat, x < y → n % 2 = 1 → 2 ^ x * n ≠ 2 ^ y * m := by
    intro x y m n hxy hn e
    obtain ⟨d, rfl⟩ : ∃ d, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
    rw [Nat.pow_add, Nat.mul_assoc] at e
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d), Nat.mul_assoc] at this
    omega
  obtain rfl : w = v := by
    rcases Nat.lt_trichotomy w v with h | h | h
    · exact absurd h₁ (key _ _ _ _ h h₂)
    · exact h
    · exact absurd h₁.symm (key _ _ _ _ h (by omega))
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp h₁⟩

/-- One step of the sequence, for `TM.DigitRun`. -/
theorem rule : Rule 2 3 (fun v _ => v) At where
  hq := by decide
  step := by
    intro k v a ρ ha h₀ h₁ ⟨h, hb⟩
    obtain rfl : ρ = 1 := by omega
    obtain ⟨e₁, e₂⟩ := odd_eq v a
    refine ⟨?_, fun i hi => ?_⟩
    · show F (Fit k) = _
      rw [h, F, e₁, e₂]; omega
    · by_cases hik : i = k
      · rw [hik, h, e₂]; omega
      · exact hb i (by omega)

theorem At_start : At 5 251 := ⟨by decide, by decide⟩

/-- A run from the term 5, the number 251, gets to a term not below `n` with more than `E + 1` binary digits. -/
def farRun (n E : Nat) : Bool := TM.DigitRun.reach 2 3 (fun v _ => v) 5 251 n (E + 1)

theorem run_of_far {n E : Nat} (h : farRun n E = true) :
    (∃ m X, n ≤ m ∧ 2 ^ (E + 1) ≤ X ∧ At m X) ∧ ∀ s, s ≤ 2 ^ E - 4 → ∃ c, steps s init = some c := by
  obtain ⟨m, X, h₁, h₂, h₃⟩ := reach_sound rule (by decide) At_start h
  refine ⟨⟨m, X, h₁, h₂, h₃⟩, fun s hs => runs_Fit m h₃.2 s ?_⟩
  rw [h₃.1]
  have : 2 ^ (E + 1) = 2 ^ E * 2 := Nat.pow_succ 2 E
  omega

/-- **No halt in the first `2^2000000 - 4` steps**, with compiled arithmetic. -/
theorem no_halt_far : ∀ s, s ≤ 2 ^ 2000000 - 4 → ∃ c, steps s init = some c :=
  (run_of_far (n := 2000000) (by native_decide)).2

end H101957
