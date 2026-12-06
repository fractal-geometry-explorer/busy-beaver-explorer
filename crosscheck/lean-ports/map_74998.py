"""1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA: the Lean three-counter map `next` / `orbit` (lean/Map.lean, with
`halts_iff`) against `nxt` and `orbit` in py/map.py, the port behind "four budgets survived" (refills at cycles 3, 8,
25 and 2,549).

map.py's `orbit` applies a whole stretch of a >= 3 at once (k = (a - 1) // 2: a -= 2k, b += 3k) and then `nxt`;
its loop is transcribed here so that the states at the start of each cycle can be compared (it prints only the
refills).  Lean's `next` is undefined (`stuck`) off the shapes the run visits (`Good`: a >= 1, and b >= 3 unless
a = b = 1 with a pair left), where map.py's `nxt` has rules of its own; those inputs are not compared.

Compared: `next` against `nxt` on every Good (a, b, c) with a, b, c < GRID; the stretch shortcut against `next`
iterated, from every (a, b, c) with 3 <= a < 600, b < 40, c < 5; the orbit from (1, 1, 4), Lean one step at a
time, at the start of every cycle (a <= 2) for FUEL steps.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"
D = os.path.join(ROOT, "holdouts", M)
FUEL = int(sys.argv[1]) if len(sys.argv) > 1 else 30000000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 60
sys.path.insert(0, os.path.join(D, "py"))
import importlib
pmap = importlib.import_module("map")

BODY = r"""open H74998
def fmt : Res → String
  | .ok a b c => s!"{a} {b} {c}"
  | .halt => "halt"
  | .stuck => "stuck"
#eval do
  let mut r := orbit 0
  let mut f := FUEL
  let mut n := 0
  while f > 0 do
    match r with
    | .ok a b c =>
      if a ≤ 2 then
        n := n + 1
        IO.println s!"o {n} {a} {b} {c}"
      r := next a b c
      f := f - 1
    | r' => IO.println s!"o {fmt r'}"; f := 0
  IO.println "end"
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | [0, a, b, c] => IO.println (fmt (next a b c))
    | [1, a, b, c] =>
      -- the stretch: next while a >= 3
      let mut s : Res := .ok a b c
      let mut go := true
      while go do
        match s with
        | .ok a' b' c' => if a' ≥ 3 then s := next a' b' c' else go := false
        | _ => go := false
      IO.println (fmt s)
    | _ => IO.println "bad"
"""


def good(a, b, c):
    return a >= 1 and (b >= 3 or (a == 1 and b == 1 and c >= 1))


def fmt(t):
    return "halt" if t is None else f"{t[0]} {t[1]} {t[2]}"


def main():
    inputs, want = [], []
    for a in range(GRID):
        for b in range(GRID):
            for c in range(GRID):
                if good(a, b, c):
                    inputs.append([0, a, b, c]); want.append(fmt(pmap.nxt(a, b, c)))
    for a in range(3, 600):
        for b in range(40):
            for c in range(5):
                k = (a - 1) // 2
                inputs.append([1, a, b, c]); want.append(fmt((a - 2 * k, b + 3 * k, c)))
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], BODY.replace("FUEL", str(FUEL)), inputs=inputs)
    k = lines.index("end")
    orb, rest = lines[:k], lines[k + 1:]
    bad = 0
    # map.py's orbit loop, transcribed: the state at the start of every cycle
    a, b, c, n = 1, 1, 4, 0
    for l in orb:
        if a >= 3:
            kk = (a - 1) // 2; a -= 2 * kk; b += 3 * kk
        n += 1
        w = f"o {n} {a} {b} {c}"
        if l != w:
            bad += 1
            if bad <= 3:
                print("MISMATCH Lean", l[:100], "map.py", w[:100])
        t = pmap.nxt(a, b, c)
        if t is None:
            break
        a, b, c = t
    if len(rest) != len(want):
        bad += 1; print("count mismatch", len(rest), len(want))
    for x, p, q in zip(inputs, rest, want):
        if p != q:
            bad += 1
            if bad <= 10:
                print("MISMATCH", x, "Lean", p, "map.py", q)
    print(M, ":", len(orb), "cycles of the orbit (", FUEL, "map steps ) and", len(want), "single maps and stretches compared;",
          bad, "mismatches")


if __name__ == "__main__":
    main()
