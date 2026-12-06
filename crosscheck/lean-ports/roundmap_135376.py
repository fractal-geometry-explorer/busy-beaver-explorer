"""1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC: DeepMind's map `next` (lean/DMMap.lean, with `halts_iff`) against
`next_round` in py/roundmap.py, the computed round map behind "no halt in 1,000,000 rounds of the map".

DM's state C k a b is 0^inf (10101)^k C> 0 1 0 1^a 0 1^b 0^inf; roundmap.py's round start (a, b) is one step
before the phase state P(0, a, [b]), the same tape as C 0 a b (a one-block list (a) is C 0 a 0).  DM's map runs
one sweep at a time (k counts them), so a round of roundmap.py is DM's run from one state with k = 0 to the next.
Compared: the round starts of the orbit from (2) = C 0 2 0 for as long as FUEL DM steps last; one round from every
(a) and (a, b) with a < GRID, b < GRID (and from NR random ones with a, b < 3000), DM iterating until k = 0 again.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC"
D = os.path.join(ROOT, "holdouts", M)
FUEL = int(sys.argv[1]) if len(sys.argv) > 1 else 30000000
GRID = int(sys.argv[2]) if len(sys.argv) > 2 else 150
NR = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
sys.path.insert(0, os.path.join(D, "py"))
import roundmap  # noqa: E402

BODY = r"""open H135376
/-- the next state with k = 0 (or none), within a fuel of steps -/
def toRound (s : State) (fuel : Nat) : String := Id.run do
  let mut cur := next s
  let mut f := fuel
  while f > 0 do
    match cur with
    | none => return "halt"
    | some (.C 0 a b) => return s!"{a} {b}"
    | some s' => cur := next s'; f := f - 1
  return "fuel"
#eval do
  let mut cur : Option State := some start
  let mut f := FUEL
  while f > 0 do
    match cur.bind next with
    | none => IO.println "o halt"; f := 0
    | some s' =>
      cur := some s'
      f := f - 1
      match s' with
      | .C 0 a b => IO.println s!"o {a} {b}"
      | _ => pure ()
  IO.println "end"
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | [a, b] => IO.println (toRound (.C 0 a b) 10000000)
    | _ => IO.println "bad"
"""


def fmt(t):
    if t == "halt":
        return "halt"
    return f"{t[0]} {t[1] if len(t) > 1 else 0}"


def main():
    rnd = random.Random(135376)
    inputs = [[a, b] for a in range(GRID) for b in range(GRID)]
    inputs += [[rnd.randrange(3000), rnd.randrange(3000)] for _ in range(NR)]
    want = [fmt(roundmap.next_round((a, b) if b else (a,))) for a, b in inputs]
    lines = lean_lines(os.path.join(D, "lean"), ["DMMap"], BODY.replace("FUEL", str(FUEL)), inputs=inputs)
    k = lines.index("end")
    orb, rest = [l[2:] for l in lines[:k]], lines[k + 1:]
    bad = 0
    t = (2,)
    for i, l in enumerate(orb):
        t = roundmap.next_round(t)
        if fmt(t) != l:
            bad += 1
            if bad <= 3:
                print("MISMATCH round", i + 1, "Lean", l[:80], "roundmap", fmt(t)[:80])
    if len(rest) != len(want):
        bad += 1; print("count mismatch", len(rest), len(want))
    nf = 0
    for x, a, b in zip(inputs, rest, want):
        if a == "fuel":
            nf += 1; continue
        if a != b:
            bad += 1
            if bad <= 10:
                print("MISMATCH", x, "Lean", a, "roundmap", b)
    print(M, ":", len(orb), "rounds of the orbit (", FUEL, "DM steps ) and", len(want) - nf, "single rounds (",
          sum(w == "halt" for w in want), "halting;", nf, "ran out of fuel, not compared ) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
