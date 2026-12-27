import PhaseMap

/-!
# The long run of the phase map, as compiled definitions

Compiled with the map (`check_long.sh`), so that `PhaseLong.lean` evaluates it with native code.
-/

namespace H66128

/-- The floor on the running time checked in `PhaseLong.lean`. -/
def longN : Nat := 10 ^ 11817000

/-- 2^25 phases are passed, with room for `longN` steps after them. -/
def longOK : Bool := passes 10000 25 longN

end H66128
