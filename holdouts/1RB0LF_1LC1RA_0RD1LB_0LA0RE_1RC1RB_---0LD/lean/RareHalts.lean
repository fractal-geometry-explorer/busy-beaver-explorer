import NormalForm

/-!
# The normal form does not exclude a halt

One tape of 97 cells in the normal form, at the rare case, from which the machine halts after 26,981 steps.  So a proof
that the machine never halts cannot use the normal form (or any larger set of tapes) alone.  It has to show that the
run from blank tape avoids the rare case, or what follows it.  Nothing here says that blank tape reaches this tape.
-/

namespace H69875

open TM

/-- The tape: J = 9, N = 0, then five numbers 3; one gap 6 and the tail b on the right. -/
def rareTape : FCfg St :=
  ⟨(List.replicate 9 u).flatten ++ [false, false] ++ (List.replicate 5 ((List.replicate 3 u).flatten ++ [false])).flatten,
    (g ++ tailW true).tail, .C⟩

set_option maxRecDepth 100000 in
theorem rareTape_eq : rareTape.toCfg = cfg [9, 0, 3, 3, 3, 3, 3] 1 [] true := rfl

set_option maxRecDepth 100000 in
theorem rare_can_halt : Normal 9 0 [3, 3, 3, 3, 3] 1 [] ∧ Halts trans (cfg [9, 0, 3, 3, 3, 3, 3] 1 [] true) := by
  refine ⟨⟨by omega, by omega, by simp, by omega, by simp⟩, ?_⟩
  have h : ((fsteps 26981 rareTape).bind fun c => some (fstep c).isNone) = some true := by decide +kernel
  cases hc : fsteps 26981 rareTape with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    have hn : fstep c = none := by simpa using h
    refine ⟨26981, c.toCfg, ?_, ?_⟩
    · rw [← rareTape_eq, FCfg.steps_eq, show TM.fsteps trans 26981 rareTape = some c from hc]; rfl
    · rw [FCfg.step_eq, show TM.fstep trans c = none from hn]; rfl

end H69875
