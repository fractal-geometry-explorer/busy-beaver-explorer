import Rounds1
import Rounds2
import Rounds3

/-!
# No halt in 10^82 steps

The 12 rounds one after the other. The number of steps of a round is at least twice the number of its exchanges.
-/

namespace H30773.Countdown

open TM TM.Talk

/-- The run from blank tape is at the tape `c12` after at least this many steps. -/
theorem reaches : At 36028306109620944500716637936093687050240232561452620978590407092912378617247012354 c12 := by
  have h0 : At 0 c0 := let ⟨m, _, e⟩ := start; ⟨m, Nat.zero_le _, e⟩
  have h1 := h0.round d1 round1
  have h2 := h1.round d2 round2
  have h3 := h2.round d3 round3
  have h4 := h3.round d4 round4
  have h5 := h4.round d5 round5
  have h6 := h5.round d6 round6
  have h7 := h6.round d7 round7
  have h8 := h7.round d8 round8
  rw [show c8 = b8 from rfl] at h8
  have h9 := h8.round d9 round9
  rw [show c9 = b9 from rfl] at h9
  have h10 := h9.round d10 round10
  have h11 := h10.round d11 round11
  have h12 := h11.round d12 round12
  obtain ⟨m, hm, e⟩ := h12
  exact ⟨m, Nat.le_trans (by decide +kernel) hm, e⟩

/-- **No halt from blank tape in the first 10^82 steps.** -/
theorem no_halt (n : Nat) (h : n ≤ 10 ^ 82) : ∃ c, steps n init = some c :=
  reaches.no_halt n (Nat.le_trans h (by decide +kernel))

end H30773.Countdown
