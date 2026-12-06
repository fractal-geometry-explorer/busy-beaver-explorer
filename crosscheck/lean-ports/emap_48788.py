"""1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB: the Lean E-step map `emap` and its orbit `ostep` / `oiter` (lean/Map.lean,
lean/Orbit.lean) against `step` in py/emap.py, the port behind "10^6 map steps without the counter running out"
(`emap.py far`, started from LAST, the E-event at step 10,826,674,709).

Compared: `emap a m` against `step(a, m)` on every a < GRID, m < GRID; the orbit of x0 = (4, 124, 9008) (counter,
gap, steps so far) one E-step at a time: the full triple after every step up to N1, then (a, m mod 10^12, steps
mod 10^12) after every 100th step up to N2; and that LAST is a point of that orbit.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
GRID = 200
sys.path.insert(0, os.path.join(D, "py"))
import emap  # noqa: E402

BODY = r"""open H48788
#eval do
  for a in [0:GRID] do
    for m in [0:GRID] do
      let r := emap a m
      IO.println s!"{r.1} {r.2.1} {r.2.2}"
  let mut x := x0
  for n in [1:N2+1] do
    x := ostep x
    if n ≤ N1 then IO.println s!"o {n} {x.1} {x.2.1} {x.2.2}"
    else if n % 100 == 0 then IO.println s!"o {n} {x.1} {x.2.1 % 1000000000000} {x.2.2 % 1000000000000}"
"""


def main():
    want = []
    for a in range(GRID):
        for m in range(GRID):
            a2, m2, t = emap.step(a, m)
            want.append(f"{max(a2, 0)} {m2} {t}")     # Lean's a - 1 is truncated at 0
    a, m, s = 4, 124, 9008
    last_seen = None
    for n in range(1, N2 + 1):
        a2, m2, t = emap.step(a, m)
        a, m, s = a2, m2, s + t
        if (s, a, m) == emap.LAST:
            last_seen = n
        if n <= N1:
            want.append(f"o {n} {a} {m} {s}")
        elif n % 100 == 0:
            want.append(f"o {n} {a} {m % 10**12} {s % 10**12}")
    body = BODY.replace("GRID", str(GRID)).replace("N1", str(N1)).replace("N2", str(N2))
    lines = lean_lines(os.path.join(D, "lean"), ["Orbit"], body)
    bad = 0
    if len(lines) != len(want):
        bad += 1; print("count mismatch", len(lines), len(want))
    for i, (x, y) in enumerate(zip(lines, want)):
        if x != y:
            bad += 1
            if bad <= 5:
                print("MISMATCH line", i, "Lean", x[:120], "py", y[:120])
    print(M, ":", GRID * GRID, "grid values and", N1 + (N2 - N1) // 100, "orbit points (every E-step to", N1,
          ", every 100th to", N2, ") compared;", bad, "mismatches; LAST is E-step", last_seen, "of the orbit")


if __name__ == "__main__":
    main()
