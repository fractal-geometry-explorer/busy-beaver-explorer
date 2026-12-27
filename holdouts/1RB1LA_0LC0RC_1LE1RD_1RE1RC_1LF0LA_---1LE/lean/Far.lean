import Doucette
import TM.DigitRun

/-!
# 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE: many terms of the sequence at once

The machine halts iff `D ↦ D + a + v`, `D = 2^v (2a + 1)`, from 5 reaches a power of two (`halts_iff_doucette`).
`TM.DigitRun` makes a long run of terms by halving, on the last digits only.

* `run_of_far`: if such a run reaches a term with more than `E + 1` binary digits, the machine does not halt in the first
  `2^E` steps.
* `no_halt_far_kernel` (kernel) and `no_halt_far` (`native_decide`): two such runs.  `FarLong.lean` makes a much longer one.
-/

namespace H31371

open TM TM.DigitRun

/-- The terms of the sequence are samples of the run. -/
theorem Dorb_sample (k : Nat) : ∀ y, Dorb k = some y → (fun D => 5 ≤ D) y ∧ ∃ n, oit nf n (some (0, 2)) = some (e y) := by
  unfold Dorb
  induction k with
  | zero => intro y h; cases h; exact ⟨by decide, 1, rfl⟩
  | succ k ih =>
    intro y h
    rw [oit_succ'] at h
    cases hk : oit G k (some 5) with
    | none => rw [hk] at h; cases h
    | some z =>
      rw [hk] at h
      obtain ⟨hz, n, hn⟩ := ih z hk
      obtain ⟨j, -, hj⟩ := G_step z y hz h
      exact ⟨Nat.le_trans hz (G_ge z y h), n + j, by rw [oit_add, hn, hj]⟩

/-- A term `D` keeps the machine running for `D - 4` steps. -/
theorem run_of_term {k D : Nat} (h : Dorb k = some D) (s : Nat) (hs : s ≤ D - 4) : ∃ c, steps s init = some c := by
  obtain ⟨hD, n, hn⟩ := Dorb_sample k _ h
  by_cases hh : ∃ i < n, (orbit i).1 = 1
  · rw [(native_aux n).2 hh] at hn; cases hn
  rw [(native_aux n).1 (fun i hi h1 => hh ⟨i, hi, h1⟩)] at hn
  have ht := H31371.reach n
  obtain ⟨p, hp⟩ : ∃ p, D - 3 = p + 1 := ⟨D - 4, by have : 5 ≤ D := hD; omega⟩
  simp only [Option.some.inj hn, e, hp] at ht
  exact runs_of_cell trans ht (i := p + 1) (Or.inr (rep_ones p _)) s (by omega)

/-- One step of the sequence, for `TM.DigitRun`. -/
theorem rule : Rule 2 1 (fun v _ => v) (fun k D => Dorb k = some D) where
  hq := by decide
  step := by
    intro k v a ρ ha h₀ h₁ h
    obtain rfl : ρ = 1 := by omega
    show oit G (k + 1) (some 5) = _
    rw [oit_succ', show oit G k (some 5) = _ from h, Nat.one_mul]
    exact G_rule v a ha

/-- A run from the term 9, the number 109, gets to a term not below `n` with more than `E + 1` binary digits. -/
def farRun (n E : Nat) : Bool := TM.DigitRun.reach 2 1 (fun v _ => v) 9 109 n (E + 1)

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

end H31371
