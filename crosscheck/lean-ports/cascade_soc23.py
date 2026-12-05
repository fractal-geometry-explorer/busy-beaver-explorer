"""1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- (and 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---, same model): Lean `f`
(lean/Cascade.lean, the step of the counter model SOC23Model.v) against `round_map` in py/model23.py, the port
behind "the model orbit avoids corners for 400,000 rounds" (it jumps over each countdown at once).

A round is the run of `f` from cfgL L 0 X to the next cfgL _ 0 _ (or none at a corner).  Lean runs `f` one step at
a time with a fuel of 10^6 steps per round (a round whose countdowns are longer is skipped); compared on every
(L, X) with 1 <= L <= 9 and 0 < X < 2^(L+1), on 1,000 random (L, X) with L <= 18 (most skipped by the fuel are
the long ones), and along the orbit from (2, 5) while the fuel lasts.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import model23  # noqa: E402

FUEL = 1000000


def main():
    rnd = random.Random(47)
    X = [(L, x) for L in range(1, 10) for x in range(1, 2 ** (L + 1))]
    for _ in range(1000):
        L = rnd.randint(1, 18)
        X.append((L, rnd.randint(1, 2 ** (L + 1) - 1)))
    body = f"""open SOC23Cascade Config
/-- the next round start from cfgL L 0 X, by single steps of f -/
def round (L x : Nat) : String := Id.run do
  let mut c := cfgL L 0 x
  for i in [0:{FUEL}] do
    match f c with
    | none => return "none"
    | some d =>
      match d with
      | cfgL l 0 y => if i > 0 || true then return s!"{{l}} {{y}}" else c := d
      | _ => c := d
  return "fuel"
#eval do
  for p in (← readInputs INPUTS) do
    match p with
    | [l, x] => IO.println (round l x)
    | _ => pure ()
#eval do
  let mut l := 2
  let mut x := 5
  for t in [0:100000] do
    let r := round l x
    IO.println s!"O {{t}} {{r}}"
    match (r.splitOn " ").map String.toNat? with
    | [some a, some b] => l := a; x := b
    | _ => return
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Cascade"], body, inputs=[list(p) for p in X])
    rl = [l for l in lines if not l.startswith("O ")]
    ol = [l for l in lines if l.startswith("O ")]
    bad = n = skipped = 0
    for (L, x), got in zip(X, rl):
        if got == "fuel":
            skipped += 1
            continue
        r = model23.round_map(L, x)
        want = "none" if r is None else f"{r[0]} {r[1]}"
        n += 1
        if got != want:
            bad += 1
            if bad < 10:
                print("MISMATCH round from", L, x, "lean", got, "model23", want)
    L, x = 2, 5
    no = 0
    for line in ol:
        _, t, got = line.split(" ", 2)
        if got == "fuel":
            break
        r = model23.round_map(L, x)
        want = "none" if r is None else f"{r[0]} {r[1]}"
        no += 1
        if got != want:
            bad += 1
            print("MISMATCH orbit round", t, "lean", got, "model23", want)
            break
        L, x = r
    print(M, ":", n, "rounds compared (", skipped, "over the fuel ) and", no, "rounds of the orbit from (2, 5);",
          bad, "mismatches")


if __name__ == "__main__":
    main()
