import Steps

/-!
# Space Needle: a million terms

The first 10^6 terms of Doucette's sequence, run once with compiled code (`check_long.sh`, about 6 minutes): none is a
power of two and the last is above `2^938000`.  So no halt in the first `2^938000` steps (more than 10^282,363).
-/

namespace H101957

open TM

/-- The term `n` places on, or `none` if one of the `n` terms from `D` on is a power of two. -/
def runF : Nat → Nat → Option Nat
  | 0, D => some D
  | n + 1, D => if odd D = 1 then none else runF n (F D)

theorem Fit_add_one (k : Nat) : Fit (k + 1) = F (Fit k) := rfl

theorem runF_spec (n : Nat) : ∀ k D, runF n (Fit k) = some D → (∀ i < n, odd (Fit (k + i)) ≠ 1) ∧ D = Fit (k + n) := by
  induction n with
  | zero => intro k D h; simp only [runF, Option.some.injEq] at h; exact ⟨fun i hi => by omega, by rw [← h]; rfl⟩
  | succ n ih =>
    intro k D h
    simp only [runF] at h
    split at h
    · cases h
    · next hk =>
      rw [← Fit_add_one] at h
      obtain ⟨h₁, h₂⟩ := ih (k + 1) D h
      refine ⟨fun i hi => ?_, by rw [h₂]; congr 1; omega⟩
      rcases i with _ | i
      · exact hk
      · rw [show k + (i + 1) = k + 1 + i by omega]; exact h₁ i (by omega)

theorem million : ((runF 1000000 6).map (fun D => decide (2 ^ 938000 + 3 ≤ D))) = some true := by native_decide

/-- **No halt in the first `2^938000` steps.** -/
theorem no_halt_long : ∀ s, s ≤ 2 ^ 938000 → ∃ c, steps s init = some c := by
  have h := million
  cases e : runF 1000000 (Fit 0) with
  | none => rw [show Fit 0 = 6 from rfl] at e; rw [e] at h; cases h
  | some D =>
    rw [show Fit 0 = 6 from rfl] at e
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    rw [← show Fit 0 = 6 from rfl] at e
    obtain ⟨h₁, h₂⟩ := runF_spec 1000000 0 D e
    intro s hs
    exact runs_Fit 1000000 (fun i hi => by simpa using h₁ i hi) s (by rw [Nat.zero_add] at h₂; omega)

end H101957

#print axioms H101957.no_halt_long
