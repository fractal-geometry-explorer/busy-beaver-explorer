import Round

/-!
# No halt in the first 1.58·10^64 steps

2,000 rounds of the proved round program with frozen stretches (`frounds`, `Round.lean`) from the first round start
(step 54), by compiled evaluation (`native_decide`, about a minute).  `BoundBig.lean` (not in `check.sh`) goes
further.  The kernel alone gets through 40 plain rounds (1,008,344 steps) in 40 s and 5 GB, less than the direct runs
of `Blank.lean`, so no kernel version is kept.
-/

namespace H147183

/-- The steps of 2,000 rounds. -/
def n2000 : Nat := 15839264961312841432542764532025747431237669548227733411087631168

theorem far : ((frounds 2000 0 q0 0).map fun x => x.2) = some n2000 := by native_decide

/-- No halt in the first `54 + n2000` steps (more than 1.58·10^64). -/
theorem no_halt_far : steps (54 + n2000) init ≠ none := by
  have h := far
  revert h
  cases e : frounds 2000 0 q0 0 with
  | none => simp
  | some x =>
    obtain ⟨q, n⟩ := x
    simp only [Option.map_some, Option.some.injEq]
    rintro rfl
    exact no_halt_of_frounds e

end H147183
