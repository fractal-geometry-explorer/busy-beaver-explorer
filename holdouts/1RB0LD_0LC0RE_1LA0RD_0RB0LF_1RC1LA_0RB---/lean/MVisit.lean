import MMachine

/-! # The visit relation of 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---

The mirror image of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---, states renamed (see `MMachine.lean`). `Vis` is the
visit relation of the family (the sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---, its `lean/Visit.lean`): the
head enters the stream `x` from the left in state `q` (on its first cell) and the first time it leaves `x` to the
left it is in state `r` and the stream is `x'`; the cell it lands on and everything left of it are untouched. -/

namespace H55410M

open TM

/-- One visit of the stream `x` in state `q`: back out on the left in state `r`, leaving `x'`. -/
def Vis (q : St) (x : Tape) (r : St) (x' : Tape) : Prop :=
  ∀ (a : Bool) (L : Tape), ∃ t, steps t ⟨cons a L, x, q⟩ = some ⟨L, cons a x', r⟩

end H55410M
