import VisitSim

/-!
# A proved no-halt bound for `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`

The machine reaches its first visit (`visit 1` with region `r0`) after 200 steps (checked by the kernel), and the
visit simulator `vrun` of `VisitSim.lean` is proved sound. Running it, compiled, for 400,000 visits gives a run of
246,112,911,822 steps without a halt; this passes the big event at visit 167,882, where the region grows to 335,809
cells. `KBound.lean` (not part of `check.sh`, see `check_kernel.sh`) proves the bound up to visit 167,881 by the
kernel alone.
-/

namespace H181043

/-- The region at the first visit. -/
def r0 : List Bool := [false, true, false, true, false, true, false, true, true, true, true, true, false, true, false,
  true, true, true, true, true, false, true, true]

theorem start_fin : fsteps 200 (TM.FCfg.blank .A) = some ⟨[], false :: true :: true :: r0, .D⟩ := by
  decide +kernel

/-- The first visit, after 200 steps. -/
theorem start : At 0 r0 200 := TM.blank_reaches trans start_fin

/-- 400,000 visits, by compiled evaluation. -/
theorem far : ((vrun 400000 0 r0 200).map fun x => x.2.2) = some 246112911822 := by native_decide

/-- No halt in the first 246,112,911,822 steps. -/
theorem no_halt_far : steps 246112911822 init ≠ none := by
  have h := far
  revert h
  cases e : vrun 400000 0 r0 200 with
  | none => simp
  | some x =>
    obtain ⟨m, r, t⟩ := x
    simp only [Option.map_some, Option.some.injEq]
    rintro rfl
    exact no_halt_before (vrun_sound _ e start)

end H181043
