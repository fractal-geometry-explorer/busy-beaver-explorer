"""1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC: the Lean doubling map `op` / `opIter` (lean/Doubling.lean, with
`halts_iff_op`) against c/odo.c (its `dump` mode), the port behind "54 resets, no halt" (10^11 operations).

odo.c's dump lists the visits S(c, a, b) = (c, 2(v - u - 1), u - 1), one after each doubling operation (2u < v),
from (c, u, v) = (0, 2, 5).  Lean iterates `op` from the same state and prints the same.  Compared: every visit up
to N1 and every 100th up to N2.
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 5000000

BODY = r"""open H50923
#eval do
  let mut s : Nat × Nat × Nat := (0, 2, 5)
  let mut k := 0
  IO.println s!"0 0 4 1"
  while k < N2 - 1 do
    let (_, u, v) := s
    match op s with
    | none => IO.println "halt"; k := N2
    | some s' =>
      if 2 * u < v then
        k := k + 1
        let (c', u', v') := s'
        if k < N1 || k % 100 == 0 then IO.println s!"{k} {c'} {2 * (v' - u' - 1)} {u' - 1}"
      s := s'
"""


def main():
    exe = "/tmp/odo50923_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "odo.c")], check=True)
    out = subprocess.run([exe, str(10 ** 15), "dump", str(N2)], capture_output=True, text=True).stdout.splitlines()
    want = [f"{k} {l}" for k, l in enumerate(out) if k < N1 or k % 100 == 0]
    lines = lean_lines(os.path.join(D, "lean"), ["Doubling"], BODY.replace("N1", str(N1)).replace("N2", str(N2)))
    bad = 0
    if len(lines) != len(want) or len(out) != N2:
        bad += 1; print("count mismatch", len(lines), len(want), len(out))
    for a, b in zip(lines, want):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", a, "C", b)
    print(M, ":", len(want), "visits compared (every visit to", N1, ", every 100th to", N2, ");", bad, "mismatches")


if __name__ == "__main__":
    main()
