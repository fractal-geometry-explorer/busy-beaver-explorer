import Chain

/-! # The orbit of `F` does get stuck (14 December 2026)

`halts_iff_of_no_stuck` (`Chain.lean`) assumes that the orbit of `F` from `d 1 0 []` never reaches a node no rule
covers. It does: after 98,042,679 moves (about 5.2·10^15 machine steps) the orbit is at
`D(147935, 309537)` next to `0 (10) 1 (10)^4011337 1 (10)^31460450 1`, an odd sweep about to use up its last pair
with two blocks right after it and no gap between them, a case `F` has no rule for.
So only `halts_iff_hybrid` (`Hybrid.lean`), which has no hypothesis, applies beyond that node.
-/

namespace H8002

/-- The node of the orbit after 98,042,679 moves. -/
def stuckNode : Node := .d 147935 309537 [(1, 1), (0, 4011337), (0, 31460450)]

/-- Compiled evaluation of 98,042,679 moves of `F`. -/
theorem orbit_98042679 : orbit 98042679 = .next stuckNode := by native_decide

theorem F_stuckNode : F stuckNode = .stuck := by decide

/-- The first stuck node: `orbit k` is `next` for every `k ≤ 98042679` and `stuck` at `k = 98042680`. -/
theorem orbit_stuck : orbit 98042680 = .stuck := by
  rw [orbit_succ, orbit_98042679]; exact F_stuckNode

theorem orbit_before_stuck : ∀ k ≤ 98042679, ∃ n, orbit k = .next n :=
  fun _ hk => orbit_next_of_le hk (by rw [orbit_98042679]; rfl)

end H8002
