import Machine

/-!
# A block list that halts (7 December 2026)

The one-cycle conjecture, as stated for every block list of blocks of length 1 mod 3, is false: the blocks
`4 1 1 1 1 1 1 4` (cells `1111 0 1 0 1 0 1 0 1 0 1 0 1 0 1111`), head on the last 1 in state D, halt.
This tape is not one the machine reaches from blank tape as far as is known; it only shows that a proof for all
block lists cannot exist and the statement has to be restricted.
-/

namespace H99198

open TM

/-- The start: blocks `4 1 1 1 1 1 1 4`, head on the last 1 in state D. -/
def counterStart : Config := ⟨(cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true blank)))))))))))))))))))), (cons true blank), .D⟩

set_option maxRecDepth 100000 in
/-- It halts. -/
theorem counter_halts : TM.Halts trans counterStart := by
  refine ⟨261, _, rfl, rfl⟩

end H99198
