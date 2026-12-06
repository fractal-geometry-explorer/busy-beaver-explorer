"""The hole maps of 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB and 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC: Lean's
`f`, `cost` and `orb` (lean/Map.lean, with `halts_iff`) against py/holemap.py, whose `hmap` gives the "map iterated
30,000 times never visits the halting case" claim (`holemap.py run`) and whose `rule` is the rule table.

The two use different coordinates: Lean's sample S(p, r) is C> 1^p 0 1^r, holemap's (N, p) is N cells with the
hole at 0-based position p, so N = p + 1 + r.  Compared: f and cost against `rule`, and f against `hmap` (in the
other coordinates), on every (p, r) with 1 <= p, r <= GRID; the orbit `orb n` against `hmap` iterated from the
run's first sample, for every n <= NORB.
"""
import sys, os, importlib.util
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

MACHINES = [("1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", "H86694"),
            ("1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC", "H53489")]
NORB = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 150
FULL = 3000

BODY = r"""open NS
def fmt : Option (Nat × Nat) → String
  | some (p, r) => s!"{p} {r}"
  | none => "halt"
#eval do
  for p in [1:GRID+1] do
    for r in [1:GRID+1] do
      IO.println s!"{fmt (f p r)} {cost p r}"
  let mut o : Option (Nat × Nat) := orb 0
  for n in [0:NORB+1] do
    -- printing a number of thousands of digits is slow: after FULL steps only the last 12 digits
    if n ≤ FULL then IO.println (fmt o) else IO.println (fmt (o.map fun (p, r) => (p % 10^12, r % 10^12)))
    o := match o with
      | some (p, r) => f p r
      | none => none
"""


def load(m):
    spec = importlib.util.spec_from_file_location("holemap_" + m[:6], os.path.join(ROOT, "holdouts", m, "py", "holemap.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    for m, ns in MACHINES:
        hm = load(m)
        body = BODY.replace("NS", ns).replace("GRID", str(GRID)).replace("NORB", str(NORB)).replace("FULL", str(FULL))
        lines = lean_lines(os.path.join(ROOT, "holdouts", m, "lean"), ["Map"], body)
        bad = nr = nh = 0
        it = iter(lines)
        for p in range(1, GRID + 1):
            for r in range(1, GRID + 1):
                got = next(it).split()
                nxt, c = hm.rule(p, r)
                if nxt == "halt":
                    want = ["halt"]
                    gotc = got[:1]      # Lean's cost is not meant for the halting case
                else:
                    want = [str(nxt[0]), str(nxt[1]), str(c)]
                    gotc = got
                h = hm.hmap(p + 1 + r, p)
                want2 = ["halt"] if h is None else [str(h[1]), str(h[0] - h[1] - 1)]
                nr += 1
                nh += nxt == "halt"
                if gotc != want or got[:len(want2)] != want2:
                    bad += 1
                    if bad <= 5:
                        print("MISMATCH", m, (p, r), "Lean", got, "rule", want, "hmap", want2)
        # the orbit
        N, p = None, None
        no = 0
        for n in range(NORB + 1):
            got = next(it)
            if n == 0:
                p, r = map(int, got.split())
                N = p + 1 + r
            q = 1 if n <= FULL else 10 ** 12
            want = f"{p % q if q > 1 else p} {(N - p - 1) % q if q > 1 else N - p - 1}" if p is not None else "halt"
            no += 1
            if got != want:
                bad += 1
                if bad <= 8:
                    print("MISMATCH", m, "orbit step", n, "Lean", got[:80], "hmap", want[:80])
            if p is not None:
                h = hm.hmap(N, p)
                N, p = (None, None) if h is None else h
        print(m, ":", nr, "rule-table entries (", nh, "halting ) and", no, "orbit samples (to n =", NORB,
              ", N with", len(str(N)), "digits ) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
