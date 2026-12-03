import Machine
import TM.RSim

/-!
# The long run of the checked accelerated simulator, as a compiled definition

Compiled with the machine (`check_big.sh`), so that `RSimLong.lean` evaluates it with specialized native code.
Written by `holdouts/rsim_deep.py`.
-/

namespace H103424

open TM TM.RS

deriving instance Hashable for St

/-- The target of the long run. -/
def longN : Nat := 10 ^ 201000

/-- The steps the checked simulator accounts for, run towards `longN` from blank tape. -/
def longRun : Nat := (runTo trans longN 1000000000000000 (TM.RS.init trans .A)).n

end H103424
