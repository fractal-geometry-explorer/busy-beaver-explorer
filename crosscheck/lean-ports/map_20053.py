"""1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE: the Lean counter map `next` / `orbit` (lean/Map.lean, with `halts_iff`)
against `nxt` and `orbit` in py/map.py, the port behind "four budget ends survived" (phases 4, 34, 683,741 and
683,742).

map.py's `orbit` applies the rounds a -> a - 2 (a >= 4) in one jump and then `nxt`; its loop is transcribed here so
that the states with a <= 3 can be compared (it prints only the budget ends).  Compared: `next` against `nxt`
(including the `stuck` cases, which map.py reproduces) on every (a, b, c, k) with a, b < GRID, c < 12, k < 3; the
orbit from (15, 7, 7, 1), Lean one round at a time, at every state with a <= 3, for FUEL rounds.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE"
D = os.path.join(ROOT, "holdouts", M)
FUEL = int(sys.argv[1]) if len(sys.argv) > 1 else 30000000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 60
sys.path.insert(0, os.path.join(D, "py"))
import importlib
pmap = importlib.import_module("map")

BODY = r"""open H20053
def fmt : Res → String
  | .ok a b c k => s!"{a} {b} {c} {k}"
  | .halt => "halt"
  | .stuck => "stuck"
#eval do
  let mut r := orbit 0
  let mut f := FUEL
  while f > 0 do
    match r with
    | .ok a b c k =>
      if a ≤ 3 then IO.println s!"o {a} {b} {c} {k}"
      r := next a b c k
      f := f - 1
    | r' => IO.println s!"o {fmt r'}"; f := 0
  IO.println "end"
  for a in [0:GRID] do
    for b in [0:GRID] do
      for c in [0:12] do
        for k in [0:3] do
          IO.println (fmt (next a b c k))
"""


def fmt(t):
    return t if isinstance(t, str) else " ".join(map(str, t))


def main():
    want = [fmt(pmap.nxt(a, b, c, k)) for a in range(GRID) for b in range(GRID) for c in range(12) for k in range(3)]
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], BODY.replace("FUEL", str(FUEL)).replace("GRID", str(GRID)))
    i = lines.index("end")
    orb, rest = lines[:i], lines[i + 1:]
    bad = 0
    x = (15, 7, 7, 1)
    n = 0
    for l in orb:
        while x[0] >= 4:      # map.py's jump
            a, b, c, k = x
            r = (a - 2) // 2
            x = (a - 2 * r, b + 3 * r, c, k)
        w = "o " + fmt(x)
        n += 1
        if l != w:
            bad += 1
            if bad <= 3:
                print("MISMATCH Lean", l[:100], "map.py", w[:100])
            break
        x = pmap.nxt(*x)
        if not isinstance(x, tuple):
            break
    if len(rest) != len(want):
        bad += 1; print("count mismatch", len(rest), len(want))
    for j, (p, q) in enumerate(zip(rest, want)):
        if p != q:
            bad += 1
            if bad <= 10:
                print("MISMATCH input", j, "Lean", p, "map.py", q)
    print(M, ":", n, "orbit states with a <= 3 (", FUEL, "rounds ) and", len(want), "grid values (",
          sum(w == "stuck" for w in want), "stuck,", sum(w == "halt" for w in want), "halt ) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
