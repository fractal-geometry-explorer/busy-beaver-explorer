"""1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB: the Lean round map `next` / `orbit` (lean/Macro.lean, with `halts_iff`)
against `next_` in py/orbit.py, the port behind "three rounds survive" (the fuels 14, 185 and 22,205,951,667,644,
132,025,548 after 138 applications) and the fuel criterion.

Compared: `next k z` against `next_(k, z)` for every k, z < GRID; the orbit from (0, 5), every state for NO steps (in full
for FULL steps, then mod 10^12).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB"
D = os.path.join(ROOT, "holdouts", M)
NO = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 400
FULL = 3000
sys.path.insert(0, os.path.join(D, "py"))
import orbit  # noqa: E402

BODY = r"""open H48709
def fmt : Option (Nat × Nat) → String
  | some (k, z) => s!"{k} {z}"
  | none => "halt"
#eval do
  for k in [0:GRID] do
    for z in [0:GRID] do
      IO.println (fmt (next k z))
  let mut o := orbit 0
  for i in [0:NO] do
    o := match o with
      | some (k, z) => next k z
      | none => none
    IO.println (fmt (if i < FULL then o else o.map fun (k, z) => (k % 10^12, z % 10^12)))
"""


def fmt(p):
    return "halt" if p is None else f"{p[0]} {p[1]}"


def main():
    want = [fmt(orbit.next_(k, z)) for k in range(GRID) for z in range(GRID)]
    p = (0, 5)
    for _ in range(NO):
        p = orbit.next_(*p) if p is not None else None
        want.append(fmt(p if len(want) < GRID * GRID + FULL or p is None else (p[0] % 10 ** 12, p[1] % 10 ** 12)))
    lines = lean_lines(os.path.join(D, "lean"), ["Macro"], BODY.replace("GRID", str(GRID)).replace("NO", str(NO)).replace("FULL", str(FULL)))
    bad = 0
    if len(lines) != len(want):
        bad += 1; print("count mismatch", len(lines), len(want))
    for i, (a, b) in enumerate(zip(lines, want)):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH line", i, "Lean", a[:100], "orbit.py", b[:100])
    print(M, ":", GRID * GRID, "grid values and", NO, "orbit steps compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
