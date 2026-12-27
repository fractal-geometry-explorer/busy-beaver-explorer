import VisitSim

/-!
# A proved no-halt bound for `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD`

The machine reaches its first visit (`visit 1` with region `[0, 1]`) after 5 steps, and the visit simulator
`vrun` of `VisitSim.lean` is proved sound. Running it, compiled, for 400,000 visits gives a run of
476,559,944,612 steps without a halt.
-/

namespace H136824

theorem start_fin : fsteps 5 (TM.FCfg.blank .A) = some ⟨[], [false, true, true, false, true], .D⟩ := by
  decide +kernel

/-- The first visit, after 5 steps. -/
theorem start : At 0 [false, true] 5 := TM.blank_reaches trans start_fin

/-- 400,000 visits, by compiled evaluation. -/
theorem far : ((vrun 400000 0 [false, true] 5).map fun x => x.2.2) = some 476559944612 := by native_decide

/-- No halt in the first 476,559,944,612 steps. -/
theorem no_halt_far : steps 476559944612 init ≠ none := by
  have h := far
  revert h
  cases e : vrun 400000 0 [false, true] 5 with
  | none => simp
  | some x =>
    obtain ⟨m, r, t⟩ := x
    simp only [Option.map_some, Option.some.injEq]
    rintro rfl
    exact no_halt_before (vrun_sound _ e start)

end H136824
