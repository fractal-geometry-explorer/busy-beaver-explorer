"""1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD: the Lean sample map `mstep` / `orbit` (lean/MapThm.lean, with
`halts_iff`) against `step` and `orbit` in py/samplemap.py, the port behind "no halt of the map in 10,000 rounds".

samplemap.orbit applies a whole B phase (m even, x >= 1: x steps of rule B) at once, as m += 4x, s ^= x & 1, x = 0;
its loop is transcribed here so that the states can be compared (the module prints only a summary).

Compared:
  * every sample of Lean's `orbit t`, one `mstep` at a time, against the accelerated Python orbit for the first
    R1 rounds (Python's states are a subsequence: Lean's sample at the start of every non-B step must be Python's);
  * `mstep` against `step` on the states of the accelerated orbit to round R2: every state of the first R3 rounds,
    every 10,000th later one and every state at an R step (m up to thousands of bits);
  * `mstep` against `step` on the grid x, m < GRID (both s), and the B-phase shortcut against `mstep` iterated x
    times for x < 300, even m < 60, both s.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD"
D = os.path.join(ROOT, "holdouts", M)
R1 = int(sys.argv[1]) if len(sys.argv) > 1 else 30
R2 = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
R3 = 300
GRID = 120
sys.path.insert(0, os.path.join(D, "py"))
import samplemap  # noqa: E402

BODY = r"""open H26350
def fmt : Option (Nat × Nat × Bool) → String
  | some (x, m, s) => s!"{x} {m} {if s then 1 else 0}"
  | none => "H"
#eval do
  -- the orbit, one map step at a time, printing the samples that are not inside a B phase
  let mut o := orbit 0
  let mut r := 0
  while r < R1 do
    match o with
    | none => IO.println "H"; r := R1
    | some (x, m, s) =>
      if !(m % 2 == 0 && 1 ≤ x) then
        IO.println s!"o {fmt o}"
        if m % 2 == 0 then r := r + 1
      o := mstep x m s
  IO.println "end"
  let xs ← readInputs INPUTS
  for v in xs do
    match v with
    | [0, x, m, s] => IO.println (fmt (mstep x m (s == 1)))
    | [1, x, m, s] =>
      let mut q : Option (Nat × Nat × Bool) := some (x, m, s == 1)
      for _ in [0:x] do
        q := match q with | some (a, b, c) => mstep a b c | none => none
      IO.println (fmt q)
    | _ => IO.println "bad"
"""


def fmt(t):
    return "H" if t is None else f"{t[0]} {t[1]} {t[2]}"


def accel_orbit(rounds, keep):
    """samplemap.orbit's loop; yields (round, state) before every non-B step"""
    x, m, s = 7, 1, 0
    r = 0
    while r < rounds:
        if m % 2 == 0 and x >= 1:
            m += 4 * x; s ^= x & 1; x = 0; continue
        keep(r, (x, m, s))
        nxt, rule = samplemap.step(x, m, s)
        if rule == "H":
            keep(r, None); return
        if rule == "R":
            r += 1
        x, m, s = nxt


def main():
    early = []
    accel_orbit(R1, lambda r, st: early.append("o " + fmt(st)))
    inputs = []
    cnt = [0]

    def keep(r, st):
        if st is None:
            return
        cnt[0] += 1
        if r < R3 or cnt[0] % 10000 == 0 or (st[0] == 0 and st[1] % 2 == 0):
            inputs.append([0, st[0], st[1], st[2]])
    accel_orbit(R2, keep)
    norb = len(inputs)
    for x in range(GRID):
        for m in range(GRID):
            for s in (0, 1):
                inputs.append([0, x, m, s])
    for x in range(1, 300):
        for m in range(0, 60, 2):
            for s in (0, 1):
                inputs.append([1, x, m, s])
    want = []
    for v in inputs:
        if v[0] == 0:
            want.append(fmt(samplemap.step(v[1], v[2], v[3])[0]))
        else:
            x, m, s = v[1:]
            want.append(fmt((0, m + 4 * x, s ^ (x & 1))))
    body = BODY.replace("R1", str(R1))
    lines = lean_lines(os.path.join(D, "lean"), ["MapThm"], body, inputs=inputs)
    k = lines.index("end")
    lo, rest = lines[:k], lines[k + 1:]
    bad = 0
    if lo != early:
        bad += 1
        for i, (a, b) in enumerate(zip(lo, early)):
            if a != b:
                print("MISMATCH orbit sample", i, "Lean", a[:100], "py", b[:100]); break
        else:
            print("orbit lengths differ", len(lo), len(early))
    if len(rest) != len(want):
        bad += 1; print("count mismatch", len(rest), len(want))
    for v, a, b in zip(inputs, rest, want):
        if a != b:
            bad += 1
            if bad <= 8:
                print("MISMATCH", str(v)[:100], "Lean", a[:100], "py", b[:100])
    print(M, ":", len(early), "orbit samples outside B phases to round", R1, "(Lean one map step at a time);",
          norb, "states of the accelerated orbit to round", R2, ";", GRID * GRID * 2, "grid states;",
          len(inputs) - norb - GRID * GRID * 2, "B-phase shortcuts compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
