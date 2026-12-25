import Jump
import Sibling

/-!
# The first 10^100 steps of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD, from states A and C

The run-length simulator of `tools/lean/TM/RLE.lean` with the moves of `Jump.lean`, from blank tape.  Every move is
proved (`jump_ok`), with the true lengths of the runs, so a result `true` is a proof that the machine does not halt
in that many steps.  Started in state C this table is the mirror image of 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD
started in state A (`Sibling.lean`), so the second run is a statement about that machine.

The two runs are evaluated by `native_decide` (17 million moves and about 4 minutes each) and
need compiled code: the command is in `check.sh`.
-/

namespace H66058

open TM

/-- `10^100`. -/
def far : Nat := 10 ^ 100

theorem of_run {N fuel : Nat} {q : St} (h : TM.run trans words jump N fuel ⟨[], [], q⟩ 0 = true) :
    ∃ d, TM.steps trans N (blankCfg q) = some d := TM.run_ok trans words jump_ok h

theorem runA : TM.run trans words jump far 100000000 ⟨[], [], .A⟩ 0 = true := by native_decide

theorem runC : TM.run trans words jump far 100000000 ⟨[], [], .C⟩ 0 = true := by native_decide

/-- **1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD makes 10^100 steps from blank tape without halting.** -/
theorem no_halt_far : ∃ d, TM.steps trans far (blankCfg .A) = some d :=
  of_run runA

theorem fromC_no_halt_far : ∃ d, TM.steps trans far (blankCfg .C) = some d :=
  of_run runC

end H66058

namespace H175040

open TM

/-- **1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD makes 10^100 steps from blank tape without halting.** -/
theorem no_halt_far : ∃ d, steps trans H66058.far (blankCfg .A) = some d := by
  obtain ⟨d, h⟩ := H66058.fromC_no_halt_far
  have h' := steps_mirror H66058.far (blankCfg .C)
  rw [mirrorCfg_blank] at h'
  exact ⟨_, h'.trans (congrArg (Option.map _) h)⟩

end H175040

#print axioms H66058.jump_reach
#print axioms H66058.jump_ok
#print axioms H66058.no_halt_far
#print axioms H175040.no_halt_far
