"""1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD: the Lean phase map `phase` (lean/Orbit.lean) against c/phasefast.c,
the C form of the same map behind "10^10 overflows without the stuck case or the landing condition".

`phasefast dump K` prints, at each of the first K overflows, the index, M, j and the string X (hex).  Lean iterates
`phase` from (0, 2, 2) and prints the same at every overflow phase (M changes), in the event terms of
lean/OrbitCheck.lean: X = Y - 2, M, j = d + 1.  Compared: all K overflows, X included.
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

sys.set_int_max_str_digits(0)
M = "1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD"
D = os.path.join(ROOT, "holdouts", M)
K = int(sys.argv[1]) if len(sys.argv) > 1 else 5000


def main():
    body = f"""open H140108
#eval do
  let mut st : Nat × Nat × Nat := (0, 2, 2)
  let mut n := 0
  let mut i := 0
  while n < {K} do
    let (d, m, y) := st
    match phase d m y with
    | none => IO.println s!"stuck {{i}}"; return
    | some (d', m', y') =>
      if m' ≠ m then
        IO.println s!"{{n}} {{m'}} {{d' + 1}} {{String.mk (Nat.toDigits 16 (y' - 2))}}"
        n := n + 1
      st := (d', m', y')
      i := i + 1
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Orbit"], body)
    exe = "/tmp/phasefast_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "phasefast.c")], check=True)
    out = subprocess.run([exe, "dump", str(K)], capture_output=True, text=True).stdout.splitlines()
    cl = {}
    for l in out:
        w = l.split()
        if len(w) == 4 and w[0].isdigit():
            cl[int(w[0])] = (int(w[1]), int(w[2]), int(w[3], 16))
    bad = n = 0
    for l in lines:
        w = l.split()
        if not (w[0].isdigit() or w[0] == "stuck"):
            continue   # a warning of the evaluator
        if w[0] == "stuck":
            bad += 1; print("Lean:", l); continue
        n += 1
        mine = (int(w[1]), int(w[2]), int(w[3], 16))
        if cl.get(int(w[0])) != mine:
            bad += 1
            print("MISMATCH overflow", w[0], "Lean (M, j)", mine[:2], "C", None if int(w[0]) not in cl else cl[int(w[0])][:2])
            if bad > 5:
                break
    print(M, ":", n, "overflows compared (M, j and the string X) against phasefast dump;", bad, "mismatches")


if __name__ == "__main__":
    main()
