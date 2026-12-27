import StacksData

/-!
# A long run of the two-stack form

The way points of `StacksData.lean` cut the run from blank tape into pieces of `wayRounds` rounds; Lean runs all
pieces, on all cores (`check_stacks.sh`, which loads the compiled code).
-/

namespace BB6e

theorem way_ok : (pieces wayRounds s0 way).all Task.get = true := by native_decide

theorem way_end : 10000000000000 ≤ (way.getLastD s0).c := by native_decide

/-- No halt in the first 10¹³ steps from blank tape. -/
theorem blank_runs_1e13 : ∃ n c, 10000000000000 ≤ n ∧ steps n init = some c := by
  obtain ⟨n, c, hn, h⟩ := no_halt_of_pieces way_ok
  exact ⟨n, c, Nat.le_trans way_end hn, h⟩

#print axioms blank_runs_1e13

end BB6e
