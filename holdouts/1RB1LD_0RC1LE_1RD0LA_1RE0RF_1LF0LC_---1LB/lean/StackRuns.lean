import StackCases

/-!
# The 5616 cases, run

By `native_decide`: these four theorems trust the Lean compiler.  (The kernel can check single cases, at about 3 seconds each.)
-/

namespace H180047.StackRuns

open FrontSteps StackCases

theorem solved_0 : (List.range 2).all (fun r => (ways[0]?.map (solved · r)).getD false) = true := by native_decide
theorem solved_1 : (List.range 2).all (fun r => (ways[1]?.map (solved · r)).getD false) = true := by native_decide
theorem solved_2 : (List.range 2).all (fun r => (ways[2]?.map (solved · r)).getD false) = true := by native_decide
theorem solved_3 : (List.range 10).all (fun r => (ways[3]?.map (solved · r)).getD false) = true := by native_decide

end H180047.StackRuns
