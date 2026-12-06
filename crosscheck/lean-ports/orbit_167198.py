"""1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE: the Lean round map `next` = `phase 1` / `orbit` (lean/Orbit.lean, with
`halts_iff`) against `step` in py/orbit.py, the closed form (j doublings found from bit lengths) behind "10^6 rounds
without a halt".  Lean's `phase` does the doublings one at a time, so this also tests the closed form.

Compared: `next N` against `step(N)` for every 8 <= N < GRID (the closed form assumes at least one doubling,
N >= 8; the orbit starts at 22 and grows) and NR random N of up to 4,000 bits; the orbit from 22 for
ROUNDS rounds (N in full for the first FULL rounds, then mod 10^12).
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE"
D = os.path.join(ROOT, "holdouts", M)
ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
NR = int(sys.argv[3]) if len(sys.argv) > 3 else 5000
FULL = 1000
sys.path.insert(0, os.path.join(D, "py"))
import orbit  # noqa: E402

BODY = r"""open H167198
def fmt : Option Nat → String
  | some n => toString n
  | none => "halt"
#eval do
  let mut o : Option Nat := some 22
  for i in [1:ROUNDS+1] do
    o := o.bind next
    IO.println (fmt (if i ≤ FULL then o else o.map (· % 10^12)))
  IO.println "end"
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | [n] => IO.println (fmt (next n))
    | _ => IO.println "bad"
"""


def fmt(n):
    return "halt" if n is None else str(n)


def main():
    rnd = random.Random(167198)
    inputs = [[n] for n in range(8, GRID)] + [[rnd.getrandbits(rnd.randrange(20, 4000))] for _ in range(NR)]
    want = [fmt(orbit.step(n)[1]) for (n,) in inputs]
    body = BODY.replace("ROUNDS", str(ROUNDS)).replace("FULL", str(FULL))
    lines = lean_lines(os.path.join(D, "lean"), ["Orbit"], body, inputs=inputs)
    k = lines.index("end")
    bad = 0
    N = 22
    for i, l in enumerate(lines[:k]):
        N = orbit.step(N)[1] if N is not None else None
        w = fmt(N if i < FULL or N is None else N % 10 ** 12)
        if l != w:
            bad += 1
            if bad <= 3:
                print("MISMATCH round", i + 1, "Lean", l[:80], "orbit.py", w[:80])
    rest = lines[k + 1:]
    if len(rest) != len(want) or k != ROUNDS:
        bad += 1; print("count mismatch", k, len(rest), len(want))
    for x, a, b in zip(inputs, rest, want):
        if a != b:
            bad += 1
            if bad <= 10:
                print("MISMATCH N =", str(x[0])[:60], "Lean", a[:60], "orbit.py", b[:60])
    print(M, ":", k, "rounds of the orbit (N then has", N.bit_length() if N else 0, "bits ) and", len(want),
          "single rounds (", sum(w == "halt" for w in want), "halting ) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
