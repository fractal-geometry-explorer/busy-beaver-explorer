import Doucette
import TM.DigitRun

/-!
# 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB: many terms of the sequence at once

The machine halts iff `D ↦ D + a + v + 2`, `D = 2^v (2a + 1)`, from 6 reaches a power of two (`halts_iff_doucette`).
`TM.DigitRun` makes a long run of terms by halving, on the last digits only.

* `run_of_far`: if such a run reaches a term with more than `E + 1` binary digits, the machine does not halt in the first
  `2^E` steps.
* `no_halt_far_kernel` (kernel) and `no_halt_far` (`native_decide`): two such runs.  `FarLong.lean` makes a much longer one.
-/

namespace H144815

open TM TM.DigitRun

/-- The terms of the sequence are samples of the run. -/
theorem Dorb_sample (k : Nat) : ∀ D, Dorb k = some D → 3 ≤ D ∧ oit f k (some 4) = some (D - 2) := by
  unfold Dorb
  induction k with
  | zero => intro D h; cases h; exact ⟨by decide, rfl⟩
  | succ k ih =>
    intro D h
    rw [oit_succ'] at h ⊢
    cases hk : oit G k (some 6) with
    | none => rw [hk] at h; cases h
    | some z =>
      rw [hk] at h
      obtain ⟨hz, hn⟩ := ih z hk
      exact ⟨Nat.le_trans hz (G_ge z D h), by rw [hn]; exact G_step z D hz h⟩

/-- A term `D` keeps the machine running for `D - 4` steps. -/
theorem run_of_term {k D : Nat} (h : Dorb k = some D) (s : Nat) (hs : s ≤ D - 4) : ∃ c, steps s init = some c := by
  obtain ⟨hD, hn⟩ := Dorb_sample k _ h
  rw [← orbit_oit] at hn
  obtain ⟨t, -, ht⟩ := orbit_run k _ hn
  obtain ⟨p, hp⟩ : ∃ p, D - 2 = p + 1 := ⟨D - 3, by omega⟩
  rw [hp] at ht
  exact runs_of_cell trans ht (i := p) (Or.inl (rep_ones p _)) s (by omega)

/-- One step of the sequence, for `TM.DigitRun`. -/
theorem rule : Rule 2 1 (fun v _ => v + 2) (fun k D => Dorb k = some D) where
  hq := by decide
  step := by
    intro k v a ρ ha h₀ h₁ h
    obtain rfl : ρ = 1 := by omega
    show oit G (k + 1) (some 6) = _
    rw [oit_succ', show oit G k (some 6) = _ from h, Nat.one_mul]
    exact G_rule v a (by omega) (by omega)

/-- A run from the term 9, the number 123, gets to a term not below `n` with more than `E + 1` binary digits. -/
def farRun (n E : Nat) : Bool := TM.DigitRun.reach 2 1 (fun v _ => v + 2) 9 123 n (E + 1)

theorem run_of_far {n E : Nat} (h : farRun n E = true) :
    (∃ m X, n ≤ m ∧ 2 ^ (E + 1) ≤ X ∧ Dorb m = some X) ∧ ∀ s, s ≤ 2 ^ E - 4 → ∃ c, steps s init = some c := by
  obtain ⟨m, X, h₁, h₂, h₃⟩ := reach_sound rule (by decide) Dorb_start h
  refine ⟨⟨m, X, h₁, h₂, h₃⟩, fun s hs => run_of_term h₃ s ?_⟩
  have : 2 ^ (E + 1) = 2 ^ E * 2 := Nat.pow_succ 2 E
  omega

/-- **No halt in the first `2^5000 - 4` steps**, in the kernel (about 10 s). -/
theorem no_halt_far_kernel : ∀ s, s ≤ 2 ^ 5000 - 4 → ∃ c, steps s init = some c :=
  (run_of_far (n := 0) (by decide +kernel)).2

/-- **No halt in the first `2^2000000 - 4` steps**, with compiled arithmetic. -/
theorem no_halt_far : ∀ s, s ≤ 2 ^ 2000000 - 4 → ∃ c, steps s init = some c :=
  (run_of_far (n := 4000000) (by native_decide)).2

end H144815
