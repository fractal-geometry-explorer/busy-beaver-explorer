import Late

/-!
# 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE: the run is the path of the map from 1

`orb_run`: the numbers of the run from blank tape are the path of `n -> 3n + 3k + 14 - 10·2^k` from 1.  The two sister machines
follow the same map from other starts.  By `TM.PowSieve.runs_apart` the three runs never share a number, and by `TM.PowSieve.few` at
most `D (D + 1)` of the `5·2^k - 2` numbers at level `k` lead to a halt within `D` rounds.
-/

namespace H87254

open TM TM.PowSieve

/-- **The run from blank tape is the path of the map from 1.** -/
theorem orb_run : ∀ i x, orbit i = some x → Run 1 i x := by
  refine run_of_orb (k := 0) rfl (by decide) (by unfold At; decide) orb_step (fun i e => ?_) (fun i x t e ht h => ?_)
  · rw [show orbit (i + 1) = (orbit i).bind next from rfl, e]; rfl
  · have hx : x = H87254.h t := by unfold Hit at h; unfold H87254.h; omega
    rw [show orbit (i + 1) = (orbit i).bind next from rfl, e]
    show next x = none
    rw [hx]; exact next_halt t ht

#print axioms orb_run
#print axioms TM.PowSieve.runs_apart
#print axioms TM.PowSieve.few

end H87254
