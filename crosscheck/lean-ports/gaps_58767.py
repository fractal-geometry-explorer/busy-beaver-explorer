"""1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD: the Lean gap counter `bounceM` / `runM` (lean/Counter.lean,
lean/Model.lean, `halts_iff_model`; `hrun_of_runM` in lean/Hybrid.lean) against py/model.py, the port behind
`model.py far` (about 10^89 bounces): `bounce` (one bounce on run-length lists) and `jump` (a run of bounces that
stop inside the leading ternary digits, applied at once).

Compared, Lean printing its flat gap lists run-length encoded: (1) every bounce of the orbit from [1, 1, 1, 1, 0] up
to N1; (2) `jump` against `runM W` (W = the jump's bounce count, when 1 <= W <= WMAX) at every orbit state up to NJ;
(3) one bounce from NR random flat gap lists (gaps 0..9, up to 12 of them), halts and stuck patterns included; where
the scan runs off the end of the list model.py raises an error (never on the run: it would stop `far`) and Lean
must say `stuck`.
The periodic extrapolation of `far` re-runs every extrapolated period with `jump` and `bounce`, so it rests on these two.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import model

N1 = int(float(sys.argv[1])) if len(sys.argv) > 1 else 20000
NJ = int(float(sys.argv[2])) if len(sys.argv) > 2 else 2000
WMAX = int(float(sys.argv[3])) if len(sys.argv) > 3 else 1000
NR = int(float(sys.argv[4])) if len(sys.argv) > 4 else 50000

BODY = r"""open H58767
def rleGo : List Nat → Nat → Nat → Array String → Array String
  | [], b, e, acc => acc.push s!"{b}^{e}"
  | x :: xs, b, e, acc => if x == b then rleGo xs b (e + 1) acc else rleGo xs x 1 (acc.push s!"{b}^{e}")
def rle : List Nat → String
  | [] => "-"
  | x :: xs => " ".intercalate (rleGo xs x 1 #[]).toList
def fmtR : Res → String
  | .next G => rle G
  | .halt => "halt"
  | .stuck => "stuck"
#eval do
  let mut r : Res := .next [1, 1, 1, 1, 0]
  for t in [1:N1+1] do
    r := runM 1 r
    IO.println s!"O {t} {fmtR r}"
#eval do
  let xs ← readInputs INPUTS
  for l in xs do
    match l with
    | w :: G => IO.println s!"J {fmtR (runM w (.next G))}"
    | [] => IO.println "J bad"
"""


def fmt(r):
    if isinstance(r, str):
        return r
    return " ".join(f"{b}^{e}" for b, e in r) if r else "-"


def main():
    random.seed(58767)
    want, inputs = [], []
    g = model.norm([[x, 1] for x in model.START])
    for t in range(1, N1 + 1):
        if t <= NJ and not isinstance(g, str):
            W, h = model.jump(g)
            if 1 <= W <= WMAX:
                inputs.append([W] + model.flat(g)); want.append(("J", fmt(h)))
        g = g if isinstance(g, str) else model.bounce(g)
        want.insert(t - 1, ("O", f"{t} {fmt(g)}"))
    nj = len(inputs)
    crash = 0
    for _ in range(NR):
        G = [random.randint(0, 9) for _ in range(random.randint(0, 12))]
        try:
            w = fmt(model.bounce(model.norm([[x, 1] for x in G])))
        except (TypeError, IndexError):
            w = "stuck"; crash += 1         # the scan ran off the list: an error in model.py, stuck in Lean
        inputs.append([1] + G); want.append(("J", w))
    body = BODY.replace("N1", str(N1))
    lines = lean_lines(os.path.join(D, "lean"), ["Model"], body, inputs=inputs)
    bad = 0 if len(lines) == len(want) else 1
    if bad:
        print("line counts differ: Lean", len(lines), "model.py", len(want))
    for l, (k, w) in zip(lines, want):
        if l.split() != [k] + w.split():
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", l[:150], "model.py", k, w[:150])
    halts = sum(1 for k, w in want[-NR:] if w == "halt") if NR else 0
    stuck = sum(1 for k, w in want[-NR:] if w == "stuck") if NR else 0
    print(M, ":", N1, "orbit bounces,", nj, "jumps (1 to", WMAX, "bounces, at orbit states to", NJ, ") and", NR,
          "random single bounces (", halts, "halt,", stuck, "stuck, of which", crash,
          "raise an error in model.py ) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
