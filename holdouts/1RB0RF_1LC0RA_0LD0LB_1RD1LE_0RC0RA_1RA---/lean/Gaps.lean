import Machine
import TM.MeetFind

/-!
# 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---: the run from blank tape, followed by `TM.Meet`

The tape is a list of irregular spots and of the alternating stretches between them.  Each meeting of the head with a spot is run
once and remembered, and when the head repeats a cycle, all the cycles that the stretches allow are done at once.
-/

namespace H118323

open TM

def ix : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The run gets as far as `N` steps; the first 3000 one by one. -/
def gaps (N : Nat) : Bool := Meet.far trans [.A, .B, .C, .D, .E, .F] ix .A 3000 N 1000000000000

theorem gaps_sound {N : Nat} (h : gaps N = true) : ∃ c, steps N init = some c := Meet.far_sound trans h

end H118323
