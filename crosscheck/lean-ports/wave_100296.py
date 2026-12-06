"""1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: the Lean digit map `next` (lean/Wave.lean, with `halts_iff`) against
`cycle` in py/model.py, the port behind "no halt in 10^7 cycles" (`model.py run 1e7`).

model.py also holds a Python mirror of the Lean map (`lean_next`, `model.py lean`); this script uses Lean's own
evaluation instead. Compared: the digit list after every cycle up to N1 and every 1,000th up to N2 from model.FIRST
(the cycle start of step 544), and NR random lists of the invariant's shape (digits >= 2, the last >= 1).
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import model

N1 = int(float(sys.argv[1])) if len(sys.argv) > 1 else 100000
N2 = int(float(sys.argv[2])) if len(sys.argv) > 2 else 3000000
NR = int(float(sys.argv[3])) if len(sys.argv) > 3 else 50000

BODY = r"""open H100296
def fmt : Option (List Nat) → String
  | some l => " ".intercalate (l.map toString)
  | none => "none"
#eval do
  let mut o : Option (List Nat) := some [FIRST]
  for t in [1:N2+1] do
    o := o.bind next
    if t ≤ N1 || t % 1000 == 0 then
      IO.println s!"O {t} {fmt o}"
#eval do
  let xs ← readInputs INPUTS
  for l in xs do
    IO.println s!"R {fmt (next l)}"
"""


def fmt(l):
    return "none" if l is None else " ".join(map(str, l))


def main():
    random.seed(100296)
    want = []
    o = list(model.FIRST)
    for t in range(1, N2 + 1):
        o = None if o is None else model.cycle(o)
        if t <= N1 or t % 1000 == 0:
            want.append(f"O {t} {fmt(o)}")
    rnd = []
    for _ in range(NR):
        k = random.randint(0, 6)
        hi = random.choice([12, 100, 10 ** 6])
        rnd.append([random.randint(2, hi) for _ in range(k)] + [random.randint(1, hi)])
    want += [f"R {fmt(model.cycle(l))}" for l in rnd]
    body = (BODY.replace("N1", str(N1)).replace("N2", str(N2))
            .replace("FIRST", ", ".join(map(str, model.FIRST))))
    lines = lean_lines(os.path.join(D, "lean"), ["Wave"], body, inputs=rnd)
    bad = 0 if len(lines) == len(want) else 1
    if bad:
        print("line counts differ: Lean", len(lines), "model.py", len(want))
    for l, w in zip(lines, want):
        if l.split() != w.split():
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", l[:150], "model.py", w[:150])
    print(M, ":", len(want) - NR, "orbit lists (every cycle to", N1, ", every 1,000th to", N2, ") and", NR,
          "random lists compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
