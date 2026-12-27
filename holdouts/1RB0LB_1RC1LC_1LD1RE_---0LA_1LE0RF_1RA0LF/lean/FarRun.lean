import Machine
import TM.CarryRun

/-!
# The long run on blocks of 8 cells, as a compiled definition

Compiled with the machine (`check_far.sh`), so that `FarLong.lean` evaluates it with native code.
-/

namespace H111009

open TM

/-- The target of the long run. -/
def farN : Nat := 10 ^ 18

/-- The table of all moves is right, and the run reaches `farN` steps. -/
def farCheck : Bool := CarryRun.check trans (CarryRun.Tab.make trans .A) .A farN (10 ^ 12)

end H111009
