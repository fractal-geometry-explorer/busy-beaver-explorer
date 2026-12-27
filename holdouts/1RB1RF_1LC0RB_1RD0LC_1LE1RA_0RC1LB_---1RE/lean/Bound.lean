import Round

/-!
# No halt in the first 998,953,811,284,152,454 steps

400 rounds of the proved round program (`Round.lean`) from the first round start (step 54), by compiled evaluation
(`native_decide`, about a minute).  The kernel alone gets through 40 rounds (1,008,344 steps) in 40 s and 5 GB, less
than the direct runs of `Blank.lean`, so no kernel version is kept.
-/

namespace H147183

theorem far : ((rounds 400 w0 0).map fun x => x.2) = some 998953811284152400 := by native_decide

/-- No halt in the first 998,953,811,284,152,454 steps. -/
theorem no_halt_far : steps 998953811284152454 init ≠ none := by
  have h := far
  revert h
  cases e : rounds 400 w0 0 with
  | none => simp
  | some x =>
    obtain ⟨w, n⟩ := x
    simp only [Option.map_some, Option.some.injEq]
    rintro rfl
    have h := no_halt_of_rounds e
    rwa [show (54 : Nat) + 998953811284152400 = 998953811284152454 from rfl] at h

end H147183
