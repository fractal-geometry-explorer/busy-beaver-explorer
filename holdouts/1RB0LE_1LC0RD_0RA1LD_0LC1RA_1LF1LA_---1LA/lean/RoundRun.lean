import TailBound

/-!
# The long run of the round map, as compiled definitions

Compiled with the map (`check_long.sh`), so that `RoundLong.lean` evaluates them with native code.
-/

namespace H30875

/-- The floor on the running time checked in `RoundLong.lean`. -/
def longN : Nat := 10 ^ 16768000

/-- 2^26 rounds are passed, with room for `longN` steps in the round after them. -/
def longOK : Bool := passes 1000000000 26 longN

/-- The exponent in `no_halt_double`. -/
def longJ : Nat := 10 ^ 8384490

/-- 2^26 rounds are passed, and the main run is then more than `3 longJ` times as long as the tail and 68 cells. -/
def longRatio : Bool := ratioOK 1000000000 26 longJ

end H30875
