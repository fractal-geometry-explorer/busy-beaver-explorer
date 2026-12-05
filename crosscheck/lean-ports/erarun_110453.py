"""1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB: the Lean era map `nxt` (lean/Era.lean, namespace Era1RB0LC) against
c/erarun.c, the run-length C form behind "10^10 eras without a halt".

`erarun --dump E` prints the list R after each of the first E eras from [3]; Lean iterates `nxt` from [3] and prints
the same.  Compared: every era up to NE.
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB"
D = os.path.join(ROOT, "holdouts", M)
NE = int(float(sys.argv[1])) if len(sys.argv) > 1 else 300000


def main():
    body = f"""open Era1RB0LC
#eval do
  let mut r : List Nat := [3]
  for e in [1:{NE + 1}] do
    match nxt r with
    | none => IO.println s!"none {{e}}"; return
    | some r' =>
      r := r'
      IO.println (" ".intercalate ((toString e) :: r.map toString))
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Era"], body)
    exe = "/tmp/erarun_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "erarun.c")], check=True)
    out = subprocess.run([exe, "--dump", str(NE)], capture_output=True, text=True).stdout.splitlines()
    cl = [l for l in out if l[:1].isdigit()]
    bad = 0
    for i, l in enumerate(lines):
        c = cl[i] if i < len(cl) else None
        if c != l:
            bad += 1
            print("MISMATCH Lean", l, "C", c)
            if bad > 5:
                break
    print(M, ":", len(lines), "eras compared against erarun --dump (C printed", len(cl), ");", bad, "mismatches")


if __name__ == "__main__":
    main()
