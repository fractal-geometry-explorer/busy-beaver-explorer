import Plane

/-!
# The present counter lasts, and a million rounds of the walk

`events_safe` needs no run: the counter pays for its own rounds.  `no_halt_million` evaluates 2^20 rounds by compiled
code (a few seconds); `PlaneLong.lean` does 2^28 (`check_big.sh`).
-/

namespace H279

/-- **No halting event before the present first counter is used up**: none among the first 131,245,843,155. -/
theorem events_safe : ∀ n, n ≤ 131245843155 → TM.orbit next s0 n ≠ none := by
  intro n hn h₀
  obtain ⟨_, -, ⟨j, hj, ho⟩, -⟩ := at_go 131245843093 62 _ _ _ at_start (by decide)
  have : ∀ k, TM.orbit next s0 (n + k) = none := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => rw [← Nat.add_assoc]; simp only [TM.orbit, ih, Option.bind]
  rw [show j = n + (j - n) by omega, this] at ho
  cases ho

theorem far16 : far 16 848000 = true := by native_decide

/-- **No halting event among the first 1,048,638, and no halt in the first `2^848000 > 10^255273` steps.** -/
theorem no_halt_million : (∀ n, n ≤ 1048638 → TM.orbit next s0 n ≠ none) ∧ ∃ c, steps (2 ^ 848000) init = some c :=
  far_sound far16 (by decide) (by decide)


end H279
