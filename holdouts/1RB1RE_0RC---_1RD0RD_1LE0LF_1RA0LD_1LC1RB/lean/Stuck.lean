import Chain

/-! # The node where the orbit of `F` was stuck (14 December 2026)

`halts_iff_of_no_stuck` (`Chain.lean`) assumes that the orbit of `F` from `d 1 0 []` never reaches a node no rule
covers. With the rules of 13 December it did: after 98,042,679 moves (about 5.2·10^15 machine steps) the orbit is at
`D(147935, 309537)` next to `0 (10) 1 (10)^4011337 1 (10)^31460450 1`, an odd sweep about to use up its last pair
with two blocks right after it and no gap between them. The cases `r_g2`, `r_g1`, `r_g1'`, `r_g0`, `r_g0'` of `F`
(added the same day, from `f_r1_*` in `Fallback.lean`) cover it: the drain moves as if the first two blocks were
c + 2 more pairs. `orbit_native` (`Chain.lean`) now runs past this node to 1.2·10^8 moves.
-/

namespace H8002

/-- The node of the orbit after 98,042,679 moves. -/
def stuckNode : Node := .d 147935 309537 [(1, 1), (0, 4011337), (0, 31460450)]

/-- Compiled evaluation of 98,042,679 moves of `F`. -/
theorem orbit_98042679 : orbit 98042679 = .next stuckNode := by native_decide

/-- `F` is no longer stuck there: the next node is D(147933, 4320879) next to `0 (10)^31460448 1` (`r_g2`). -/
theorem F_stuckNode : F stuckNode = .next (.d 147933 4320879 [(1, 31460448)]) := by decide

theorem orbit_after_stuckNode : orbit 98042680 = .next (.d 147933 4320879 [(1, 31460448)]) := by
  rw [orbit_succ, orbit_98042679]; exact F_stuckNode

end H8002
