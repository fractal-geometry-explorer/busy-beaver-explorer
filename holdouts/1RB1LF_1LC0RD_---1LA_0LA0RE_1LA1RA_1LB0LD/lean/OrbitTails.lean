import OrbitFast

/-! The tails of the first 2^28 rounds from blank tape, for `OrbitRun.lean` (a wrong or missing tail could only make the
run fail).  Written by `py/halt_distance.py orbit` from the output of `c/r3orbit.c`. -/

namespace H176107

def orbitTails : Array (List Bool) := #[
  [],
  [false, true, true],
  [false, true, false, true, true, true],
  [false, true, true, false, true],
  [false, true, true, false, true, true, true],
  [false, true, false, true, true, true, true, true, true, true],
  [false, true, true, false, true, false, true, true],
  [false, true, true, false, true, true, true, true, true],
  [false, true, true, false, true, true, true, false, true, true],
  [false, true, false, true, true, true, true, true, true, true, false, true, true],
  [false, true, true, false, true, false, true, true, false, true, true],
  [false, true, true, false, true, true, true, true, true, false, true, true],
  [false, true, true, false, true, true, true, false, true, true, false, true, true],
  [false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, true, true, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, true, true, true, true, true],
  [false, true, true, false, true, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true],
  [false, true, true, false, true, true, true, true],
  [false, true, true, false, true, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, false, true, true, true],
  [false, true, true, false, true, true, true, false, true, true, true, true, true, true],
  [false, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, true],
  [false, true, true, false, true, true, true, false, true],
  [false, true, false, true, true, true, true, true, true, true, true, true, true, true],
  [false, true, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, true, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, true, true, true, true],
  [false, true, true, false, true, true, true, false, true, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true, true],
  [false, true, true, false, true, false, true],
  [false, true, false, true, true, true, false, true, true, false, true],
  [false, true, true, false, true, true, true, true, true, true, true, true, true],
  [false, true, true, false, true, false, true, true, true, false, true, true, true],
  [false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, true, true, true, true, false, true, true, false, true],
  [false, true, true, false, true, true, true, true, true, true, true],
  [false, true, true, false, true, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, true, false, true, true, true, true],
  [false, true, true, false, true, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, true, true, true, true, true, true],
  [false, true, true, false, true, false, true, true, true, true]]

end H176107
