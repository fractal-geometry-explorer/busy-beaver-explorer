import RoundMap

/-!
# The long run of the round map, as compiled definitions

Compiled with the map (`check_long.sh`), so that `RoundLong.lean` evaluates it with native code.
-/

namespace H30875

/-- The floor on the running time checked in `RoundLong.lean`. -/
def longN : Nat := 10 ^ 16768000

/-- 2^26 rounds are passed, with room for `longN` steps in the round after them. -/
def longOK : Bool := passes 1000000000 26 longN

end H30875
