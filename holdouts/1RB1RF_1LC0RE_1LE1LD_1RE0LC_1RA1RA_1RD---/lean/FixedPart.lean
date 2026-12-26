import Twin

/-!
# The fixed left part of the list alone does not prevent a halt

The run of 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB rebuilds the same left part of its list again and again.  Here are the first 20 of those
blocks, followed by 23 blocks of 2: from this round tape the machine halts after 2,461,508 steps.  So "the list begins with the fixed part"
is not an invariant that excludes a halt; it has to be combined with a bound on the blocks of 2 at the right end.

`native_decide`.
-/

namespace H27795

open TM

/-- Cells left of the head on the round tape of a list, nearest first. -/
def listCells (l : List Nat) : List Bool := (1 :: l.reverse).flatMap (fun k => List.replicate k true ++ [false])

/-- The first 20 blocks of the fixed part, then 23 blocks of 2. -/
def twenty : List Nat := [12, 5, 5, 8, 2, 2, 5, 5, 5, 5, 5, 8, 5, 5, 8, 5, 5, 5, 5, 8] ++ List.replicate 23 2

theorem fixed_part_halts : ((fsteps 2461508 ⟨listCells twenty, [], .A⟩).map (fun c => (fstep c).isNone)) = some true := by
  native_decide

theorem fixed_part_halts' : Halts trans (FCfg.toCfg ⟨listCells twenty, [], .A⟩) := by
  have h := fixed_part_halts
  cases hc : fsteps 2461508 ⟨listCells twenty, [], .A⟩ with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none] at h
    refine ⟨2461508, c.toCfg, ?_, ?_⟩
    · rw [FCfg.steps_eq]; exact congrArg (Option.map FCfg.toCfg) hc
    · rw [FCfg.step_eq]; exact congrArg (Option.map FCfg.toCfg) h

end H27795
