import Run11

/-!
# The run from blank tape through loop 3, in the kernel

`Run00.lean` ... `Run11.lean` (written by `py/run_chain.py`) chain 1,162 links from blank tape to the left-end event
at step 501,539,030, where loop 3 starts: `0^inf B> 0 0 a^10 0 a b a^1232 0 a b^274 1`.  This file adds the 616 turns
of loop 3 (`main_loops`), so the machine runs from blank tape through the end of loop 3 without halting.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace H68492.Run

open TM H68492

/-- The tape beyond the a-block of the loops: `0 a b^274 1`, and blank tape. -/
def Wl : List (List Bool × Nat) := [(wb, 274), (T, 1)]

/-- **From blank tape to the start of loop 3** (step 501,539,030 of the run). -/
theorem reaches_loop3 : ∃ t, steps t init = some (ev 10 1 1232 (den Wl)) := by
  have h := chain R153872 (glueE (c₁ := S153872l) (c₂ := S153872r) (d₁ := [])
    (d₂ := (F, 1) :: (F, 1) :: (wa, 10) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, 1) :: (wa, 1232) :: (F, 1) :: (T, 1) :: (F, 1) :: Wl)
    (main_loops_den Wl 0 0 1232) (den_congr (by decide +kernel)) (den_congr (by decide +kernel))
    (den_congr (by decide +kernel)) (den_congr (by decide +kernel)))
  exact h

/-- **Through loop 3**: from blank tape the machine reaches the end of loop 3, 616 turns later, without halting. -/
theorem through_loop3 : ∃ t, steps t init = some (ev 3706 617 0 (den Wl)) :=
  chain reaches_loop3 (main_loops 616 0 0 (den Wl))

end H68492.Run
