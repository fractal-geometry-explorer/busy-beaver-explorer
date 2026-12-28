import Machine
import TM.Duet

/-!
# 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD: the run from blank tape, followed by `TM.Duet`

The tape is cut in front of the head, and the two halves answer each other.  Where the visits at the cut repeat a short word
very many times, all of them are taken at once, and each half is followed through its blocks of eight cells.
-/

namespace H21606

open TM

def ix : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

instance : Inhabited St := ⟨.A⟩

/-- The run gets as far as `2^N` repetitions of one word at one place. -/
def far (N : Nat) : Bool := Dlg.farBlank trans #[.A, .B, .C, .D, .E, .F] ix .A 8 N 1000000

theorem far_sound {N : Nat} (h : far N = true) : ∃ n c, 2 ^ N ≤ n + 1 ∧ steps n init = some c :=
  Dlg.farBlank_sound trans _ ix .A 8 N _ h

end H21606
