import Machine
import TM.SpanFind

/-!
# 1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF: the run from blank tape, followed by `TM.Span`

The tape is a list of irregular spots and of stretches between them, each one word repeated many times.
Each meeting of the head with a spot is run once and remembered, and when the head repeats a cycle, all the cycles that the stretches
allow are done at once.
-/

namespace H168752

open TM

instance : Inhabited St := ⟨.A⟩

/-- The number of a state. -/
def ix : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The run gets as far as `N` steps. -/
def spans (N : Nat) : Bool := Span.far trans ix .A N 1000000000000

theorem spans_sound {N : Nat} (h : spans N = true) : ∃ c, steps N init = some c := Span.far_sound trans h

end H168752
