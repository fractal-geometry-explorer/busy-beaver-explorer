"""1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---: the Lean counter model `bounceM` / `runM` (lean/Model.lean, with
`halts_iff_model`) against `bounce_lean` and `jump` in py/model.py, the exact model behind py/skip.py, py/cycle.py,
py/aphase.py and py/rightpart.py (19,437,497,185 rounds, each tested against model.py at round starts).

Compared:
  * the orbit from the counter of step 403, (0; (1,5), (0,0)): the state after every bounce up to NB;
  * one bounce from NR random states (digits 0 to 3, sizes 0 to 4, up to 7 groups, so the halting and the
    never-seen turning cases are hit too);
  * `jump` (many bounces at once) against `runM D` at those of the first NJ orbit states where jump takes
    2 <= D <= DMAX bounces.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---"
D = os.path.join(ROOT, "holdouts", M)
NB = int(sys.argv[1]) if len(sys.argv) > 1 else 50000
NR = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
DMAX = 2000
NJ = 20000     # jumps are tried at the first NJ orbit states
sys.path.insert(0, os.path.join(D, "py"))
import model  # noqa: E402

BODY = r"""open H40361
def fmt : Res → String
  | .next n0 G => s!"{n0} {G}"
  | .halt => "halt"
  | .stuck => "stuck"
def toG : List Nat → List (Nat × Nat)
  | a :: b :: r => (a, b) :: toG r
  | _ => []
#eval do
  let mut r : Res := .next 0 [(1, 5), (0, 0)]
  for _ in [0:NB] do
    match r with
    | .next n0 G => r := bounceM n0 G; IO.println (fmt r)
    | _ => pure ()
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | k :: n0 :: g => IO.println (fmt (runM k (.next n0 (toG g))))
    | _ => IO.println "bad input"
"""


def fmt(r):
    return "halt" if r[0] == 'halt' else f"{r[1]} {r[2]}"


def main():
    rnd = random.Random(40361)
    py, s = [], model.START
    orbit = []
    for _ in range(NB):
        r = model.bounce_lean(*s)
        py.append(fmt(r))
        if r[0] == 'halt':
            break
        orbit.append(s)
        s = (r[1], r[2])
    inputs, want = [], []
    for _ in range(NR):
        G = [(rnd.randrange(4), rnd.randrange(5)) for _ in range(rnd.randrange(8))]
        if rnd.random() < 0.5:     # more empty groups, the rare cases
            G = [g if rnd.random() < 0.5 else (0, 0) for g in G]
        n0 = rnd.randrange(6)
        inputs.append([1, n0] + [v for g in G for v in g])
        want.append(fmt(model.bounce_lean(n0, G)))
    nj = 0
    for (n0, G) in orbit[:NJ]:
        Dj, n1, G1 = model.jump(n0, G)
        if 2 <= Dj <= DMAX:
            inputs.append([Dj, n0] + [v for g in G for v in g])
            want.append(f"{n1} {list(G1)}")
            nj += 1
    body = BODY.replace("NB", str(NB))
    lines = lean_lines(os.path.join(D, "lean"), ["Model"], body, inputs=inputs)
    bad = 0
    got_orbit, got_in = lines[:len(py)], lines[NB:]
    for i, (a, b) in enumerate(zip(got_orbit, py)):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH orbit bounce", i + 1, "Lean", a[:200], "py", b[:200])
    for i, (a, b) in enumerate(zip(got_in, want)):
        if a != b:
            bad += 1
            if bad <= 10:
                print("MISMATCH input", inputs[i][:20], "Lean", a[:200], "py", b[:200])
    if len(got_orbit) != len(py) or len(got_in) != len(want):
        bad += 1
        print("count mismatch", len(lines), len(py), len(want))
    nh = sum(w == "halt" for w in want)
    print(M, ":", len(py), "orbit bounces,", NR, "random single bounces (", nh, "halts ),", nj,
          "jumps of 2 to", DMAX, "bounces compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
