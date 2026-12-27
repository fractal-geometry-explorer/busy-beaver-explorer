import Doucette
import TM.DigitRun

/-!
# 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB: many terms of the sequence at once

The machine halts iff `D ↦ D + a + v + ρ + 2`, `D = 3^v (3a + ρ)`, from 4 reaches a power of three that stops it
(`halts_iff_doucette`).
`TM.DigitRun` makes a long run of terms by halving, on the last digits only.

* `run_of_far`: if such a run reaches a term with more than `E + 1` binary digits, the machine does not halt in the first
  `2^E` steps.
* `no_halt_far` (`native_decide`): one such run.  `FarLong.lean` makes a much longer one.
-/

namespace H86694

open TM TM.DigitRun

/-- The terms of the sequence are samples of the run. -/
theorem Dorb_sample (k : Nat) : ∀ y, Dorb k = some y → I y ∧ ∃ n, oit nf n (some (3, 1)) = some (e y) := by
  unfold Dorb
  induction k with
  | zero => intro y h; cases h; exact ⟨⟨by decide, by decide⟩, 0, rfl⟩
  | succ k ih =>
    intro y h
    rw [oit_succ'] at h
    cases hk : oit G k (some (4, 1)) with
    | none => rw [hk] at h; cases h
    | some z =>
      rw [hk] at h
      obtain ⟨hz, n, hn⟩ := ih z hk
      obtain ⟨j, -, hj⟩ := G_step z y hz h
      exact ⟨G_inv z y hz h, n + j, by rw [oit_add, hn, hj]⟩

/-- A term `D` keeps the machine running for `D - 4` steps. -/
theorem run_of_term {k D r : Nat} (h : Dorb k = some (D, r)) (s : Nat) (hs : s ≤ D - 4) : ∃ c, steps s init = some c := by
  obtain ⟨-, n, hn⟩ := Dorb_sample k _ h
  rw [← orb_oit] at hn
  obtain ⟨hp, -, t, -, ht⟩ := reach n _ _ hn
  obtain ⟨p, hp'⟩ : ∃ p, D - 1 = p + 1 := ⟨D - 1 - 1, by omega⟩
  simp only [hp'] at ht
  exact runs_of_cell trans ht (i := p) (Or.inr (rep_ones p _)) s (by omega)

/-- One step of the sequence, for `TM.DigitRun`. -/
theorem rule : Rule 3 1 (fun v ρ => v + ρ + 2) (fun k D => Dorb k = some (D, 1)) where
  hq := by decide
  step := by
    intro k v a ρ ha h₀ h₁ h
    show oit G (k + 1) (some (4, 1)) = _
    rw [oit_succ', show oit G k (some (4, 1)) = _ from h, Nat.one_mul]
    refine (G_rule v a ρ 1 (by omega) (by omega)).trans ?_
    congr 2; omega

/-- A run from the term 9, the number 137, gets to a term not below `n` with more than `E + 1` binary digits. -/
def farRun (n E : Nat) : Bool := TM.DigitRun.reach 3 1 (fun v ρ => v + ρ + 2) 9 137 n (E + 1)

theorem run_of_far {n E : Nat} (h : farRun n E = true) :
    (∃ m X, n ≤ m ∧ 2 ^ (E + 1) ≤ X ∧ Dorb m = some (X, 1)) ∧ ∀ s, s ≤ 2 ^ E - 4 → ∃ c, steps s init = some c := by
  obtain ⟨m, X, h₁, h₂, h₃⟩ := reach_sound rule (by decide) Dorb_start h
  refine ⟨⟨m, X, h₁, h₂, h₃⟩, fun s hs => run_of_term h₃ s ?_⟩
  have : 2 ^ (E + 1) = 2 ^ E * 2 := Nat.pow_succ 2 E
  omega

/-- **No halt in the first `2^2000000 - 4` steps**, with compiled arithmetic. -/
theorem no_halt_far : ∀ s, s ≤ 2 ^ 2000000 - 4 → ∃ c, steps s init = some c :=
  (run_of_far (n := 4000000) (by native_decide)).2

end H86694
