import RunChain

/-!
# The run from blank tape through loops 3 and 4, in the kernel

`Run00.lean` ... (written by `py/run_chain.py`, last file `RunChain.lean`) chain 1,361 links from blank tape to the
left-end event at step 8,435,832,377, where loop 4 starts: `0^inf B> 0 0 a^10 0 a b a^3842 0 a b^854 1`.  It passes
the start of loop 3 (step 501,539,030, `0 0 a^10 0 a b a^1232 0 a b^274 1`).  This file adds the turns of the loops
(`main_loops`): 616 for loop 3 and 1,921 for loop 4, so the machine runs from blank tape through the end of loop 4
without halting.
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

/-- The tape beyond the a-block of loop 4: `0 a b^854 1`, and blank tape. -/
def Wl4 : List (List Bool × Nat) := [(wb, 854), (T, 1)]

/-- **From blank tape to the start of loop 4** (step 8,435,832,377 of the run). -/
theorem reaches_loop4 : ∃ t, steps t init = some (ev 10 1 3842 (den Wl4)) := by
  have h := chain R982306 (glueE (c₁ := S982306l) (c₂ := S982306r) (d₁ := [])
    (d₂ := (F, 1) :: (F, 1) :: (wa, 10) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, 1) :: (wa, 3842) :: (F, 1) :: (T, 1) :: (F, 1) :: Wl4)
    (main_loops_den Wl4 0 0 3842) (den_congr (by decide +kernel)) (den_congr (by decide +kernel))
    (den_congr (by decide +kernel)) (den_congr (by decide +kernel)))
  exact h

/-- **Through loop 4**: from blank tape the machine reaches the end of loop 4, 1,921 turns later, without halting. -/
theorem through_loop4 : ∃ t, steps t init = some (ev 11536 1922 0 (den Wl4)) :=
  chain reaches_loop4 (main_loops 1921 0 0 (den Wl4))

end H68492.Run
