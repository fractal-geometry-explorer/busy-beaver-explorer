import Long1
import Long2
import Long3
import Long4

/-!
# No halt in the first 10^28 steps

The run of `Cost.lean` with compiled code: 2^32 = 4,294,967,296 visits in eight pieces of 2^29 (`Long1.lean` to
`Long4.lean`, checked at the same time).  Not in `check.sh`: run `check_long.sh` (about 6 minutes on four cores).  The lists between the pieces come from the same map in C
(`c/pieces.c`).
-/

set_option autoImplicit false

namespace H68273

open TM

/-- **The machine does not halt in its first 10^28 steps from blank tape.** -/
theorem no_halt_28 : ∃ c, steps (10 ^ 28) init = some c := by
  obtain ⟨u1, e1, t1⟩ := runC_sound _ piece_1
  obtain ⟨u2, e2, t2⟩ := runC_sound _ piece_2
  obtain ⟨u3, e3, t3⟩ := runC_sound _ piece_3
  obtain ⟨u4, e4, t4⟩ := runC_sound _ piece_4
  obtain ⟨u5, e5, t5⟩ := runC_sound _ piece_5
  obtain ⟨u6, e6, t6⟩ := runC_sound _ piece_6
  obtain ⟨u7, e7, t7⟩ := runC_sound _ piece_7
  obtain ⟨u8, e8, t8⟩ := runC_sound _ piece_8
  obtain ⟨k, hk, s⟩ := (((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans t8)
  obtain ⟨i, hi⟩ : ∃ i, 66 + k = 10 ^ 28 + i := ⟨66 + k - 10 ^ 28, by omega⟩
  have := steps_seq H68273.trans start s
  rw [hi] at this
  exact steps_le H68273.trans this

end H68273

#print axioms H68273.no_halt_28
