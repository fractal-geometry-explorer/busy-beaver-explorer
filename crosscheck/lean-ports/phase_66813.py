"""1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA: the Lean phase map `phase` / `phaseSteps` (lean/Resets.lean,
`phaseRun_spec`) against `step` in py/m7map.py, the table that runs level 1 (2177 phases, about 10^1543 steps);
and the Lean digit map `fd` (lean/DigitMap.lean) against py/orbitfast.py, the exact orbit of 22 behind the level-2
statistics.

Compared: (1) phase and its step count on every (n, r, t) with n < NG, r < 5, t < 9 (m7map has no `none` rows: where
Lean says `none` the input is counted, not compared); (2) the whole level-1 orbit from (17, 0, 6805) at step
374,475,636 (n, r, t and the summed step count after every phase, full numbers) until `phase` gives none;
(3) the digit orbit of 22 for KD steps: every r_k, and x_k mod 10^20 at every 1,000th k (orbitfast's samples),
and x_KD mod 10^20 with its digit count. orbitfast needs gmpy2 (pip install gmpy2).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import m7map
import orbitfast

NG = int(float(sys.argv[1])) if len(sys.argv) > 1 else 2000
KD = int(float(sys.argv[2])) if len(sys.argv) > 2 else 100000

BODY = r"""open H66813
#eval do
  let xs ← readInputs INPUTS
  for l in xs do
    match l with
    | [n, r, t] =>
      match phase (n, r, t) with
      | some (a, b, c) => IO.println s!"G {a} {b} {c} {phaseSteps (n, r, t)}"
      | none => IO.println "G none"
    | _ => IO.println "G bad"
#eval do
  let mut x : Nat × Nat × Nat := (17, 0, 6805)
  let mut s : Nat := 374475636
  let mut i := 0
  let mut go := true
  while go do
    match phase x with
    | some y =>
      s := s + phaseSteps x
      x := y
      i := i + 1
      IO.println s!"P {i} {x.1} {x.2.1} {x.2.2} {s}"
    | none => go := false
#eval do
  let mut x : Nat := 22
  let mut rs : String := ""
  for k in [0:KD] do
    if k % 1000 == 0 then
      IO.println s!"X {k} {x % 10 ^ 20}"
    rs := rs.push (Char.ofNat (48 + dr x))
    x := fd x
  IO.println s!"E {x % 10 ^ 20} {(toString x).length}"
  IO.println s!"R {rs}"
"""


def main():
    grid = [[n, r, t] for n in range(NG) for r in range(5) for t in range(9)]
    body = BODY.replace("KD", str(KD))
    lines = lean_lines(os.path.join(D, "lean"), ["Resets", "DigitMap"], body, inputs=grid)
    G = [l for l in lines if l.startswith("G ")]
    P = [l for l in lines if l.startswith("P ")]
    X = [l for l in lines if l.startswith(("X ", "E ", "R "))]
    bad = 0 if len(G) == len(grid) else 1
    none = 0
    for g, (n, r, t) in zip(G, grid):
        if g == "G none":
            none += 1
            continue
        a, b, c, s = m7map.step(n, r, t)
        if g.split()[1:] != [str(a), str(b), str(c), str(s)]:
            bad += 1
            if bad <= 5:
                print("MISMATCH phase", (n, r, t), "Lean", g, "m7map", (a, b, c, s))
    n, r, t, S = 17, 0, 6805, 374475636
    for i, p in enumerate(P, 1):
        n, r, t, s = m7map.step(n, r, t)
        S += s
        if p.split()[1:] != [str(i), str(n), str(r), str(t), str(S)]:
            bad += 1
            if bad <= 5:
                print("MISMATCH orbit phase", i, "Lean", p[:150])
    x, rs, los = orbitfast.run(KD, chunk=1 << 14, sample=1000)
    want = [f"X {k} {v}" for k, v in los]
    want += [f"E {int(x % 10 ** 20)} {len(x.digits(10))}", "R " + "".join(map(str, rs))]
    if len(want) != len(X):
        bad += 1
        print("digit orbit: line counts differ", len(X), len(want))
    for l, w in zip(X, want):
        if l != w:
            bad += 1
            if bad <= 5:
                print("MISMATCH digit orbit Lean", l[:120], "orbitfast", w[:120])
    print(M, ":", len(grid) - none, "phase-table entries (", none, "none in Lean ),", len(P),
          "phases of the level-1 orbit (to n with", len(str(n)), "digits, r =", r, ", t =", t, "), and the digit orbit"
          " of 22 for", KD, "steps (every r, x mod 10^20 every 1,000th) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
