import Rounds
import TM.Fin

/-!
# 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB: a list of blocks that halts

The tape `0^inf D> 0 (10)^2 s (10)^5 s (10)^1 s (10)^3 s (10)^2 s (10)^0 s (10)^4 1 0^inf` with `s = 01100` has the
form of the records at the left end, with every separator whole, and the machine makes 31,746 steps from it and then halts.  So an
invariant that allows every list of blocks of this form cannot prove that the machine runs for ever.  The run
from blank tape has not been seen to reach this list.
-/

namespace H166700

open TM

/-- `(10)^n1 s (10)^n2 s ... (10)^nk 1`, as a word. -/
def listWord : List Nat → List Bool
  | [] => [true]
  | [n] => (List.replicate n [true, false]).flatten ++ [true]
  | n :: ns => (List.replicate n [true, false]).flatten ++ [false, true, true, false, false] ++ listWord ns

/-- `0^inf D> 0 (10)^n1 s (10)^n2 s ... (10)^nk 1 0^inf` -/
def listCfg (ns : List Nat) : Config := ⟨blank, app (false :: listWord ns) blank, .D⟩

/-- The run of the list 2, 5, 1, 3, 2, 0, 4 on finite tapes ends, after 31,746 steps, in `C` reading a 1. -/
theorem list_run : (fsteps 31746 ⟨[], false :: listWord [2, 5, 1, 3, 2, 0, 4], .D⟩).map
    (fun c => (c.st, c.r.headD false)) = some (.C, true) := by
  decide +kernel

/-- **A list of blocks from which the machine halts.** -/
theorem list_halts : TM.Halts trans (listCfg [2, 5, 1, 3, 2, 0, 4]) := by
  have h := list_run
  cases e : fsteps 31746 ⟨[], false :: listWord [2, 5, 1, 3, 2, 0, 4], .D⟩ with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨31746, c.toCfg, ?_, ?_⟩
    · have hs := FCfg.steps_eq trans 31746 ⟨[], false :: listWord [2, 5, 1, 3, 2, 0, 4], .D⟩
      rw [show TM.fsteps trans 31746 _ = _ from e] at hs
      exact hs
    · rw [FCfg.step_eq]
      simp only [TM.fstep, h.1, h.2, trans, Option.map_none]

end H166700
