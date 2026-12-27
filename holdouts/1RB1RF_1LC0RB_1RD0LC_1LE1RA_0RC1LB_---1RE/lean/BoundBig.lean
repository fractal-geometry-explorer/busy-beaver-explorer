import Round

/-!
# No halt in the first 10^594 steps

20,000 rounds of the proved round program with frozen stretches (`frounds`, `Round.lean`) from the first round start,
by compiled evaluation (`native_decide`, about 18 minutes; `check_big.sh`, not part of `check.sh`).  At the end
34,727 pieces are frozen in 200 stretches and 2,011 are active.
-/

namespace H147183

theorem far_big : ((frounds 20000 0 q0 0).map fun x => decide (10 ^ 594 ≤ 54 + x.2)) = some true := by
  native_decide

/-- No halt in the first 10^594 steps. -/
theorem no_halt_big : steps (10 ^ 594) init ≠ none := by
  have h := far_big
  revert h
  cases e : frounds 20000 0 q0 0 with
  | none => simp
  | some x =>
    obtain ⟨q, n⟩ := x
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq]
    intro hn
    have h1 := no_halt_of_frounds e
    cases h2 : steps (54 + n) init with
    | none => exact absurd h2 h1
    | some c =>
      obtain ⟨c', hc'⟩ := TM.steps_le trans (show steps (10 ^ 594 + (54 + n - 10 ^ 594)) init = some c by
        rw [show 10 ^ 594 + (54 + n - 10 ^ 594) = 54 + n by omega]; exact h2)
      intro h
      have h' : TM.steps trans (10 ^ 594) init = none := h
      rw [hc'] at h'
      cases h'

end H147183
