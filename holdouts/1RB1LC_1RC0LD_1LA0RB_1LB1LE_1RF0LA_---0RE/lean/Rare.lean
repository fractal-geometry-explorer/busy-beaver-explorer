import Late

/-!
# 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE: the run is the path of the map from 10

`orb_run`: the numbers of the run from blank tape are the path of `n -> 3n + 3k + 14 - 10·2^k` from 10.  The two sister machines
follow the same map from other starts.  By `TM.PowSieve.runs_apart` the three runs never share a number, and by `TM.PowSieve.few` at
most `D (D + 1)` of the `5·2^k - 2` numbers at level `k` lead to a halt within `D` rounds.
-/

namespace H167198

open TM TM.PowSieve

/-- **The run from blank tape is the path of the map from 10.** -/
theorem orb_run : ∀ i x, orb i = some x → Run 10 i x := by
  refine run_of_orb (k := 1) rfl (by decide) (by unfold At; decide) orb_step (fun i e => ?_) (fun i x t e ht h => ?_)
  · unfold orb at *
    rw [Option.map_eq_none_iff] at *
    rw [show orbit (i + 1) = (orbit i).bind next from rfl, e]; rfl
  · have hx : x = H167198.h t := by unfold Hit at h; unfold H167198.h; omega
    have : 0 < x := by have := pow_facts t; have := pow_mod3 t; unfold Hit at h; omega
    unfold orb
    rw [show orbit (i + 1) = (orbit i).bind next from rfl, orbit_of_orb e this]
    show (next (2 * x + 2)).map _ = _
    rw [hx, next_halt t ht]; rfl

#print axioms orb_run
#print axioms TM.PowSieve.runs_apart
#print axioms TM.PowSieve.few

end H167198
