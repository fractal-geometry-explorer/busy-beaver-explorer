"""1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA: the Lean node map `F` (lean/Map.lean) against c/orbit.c, "the map F
transcribed", behind "10^8 returns, no halt".

`orbit R E` prints a line every E returns to S: the return count, X (the p-node 0 X that follows) and the node count.
Lean iterates `F` from `s 7` and prints the same.  Compared: every return up to NR1, every 1,000th up to NR2.
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA"
D = os.path.join(ROOT, "holdouts", M)
NR1 = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
NR2 = int(sys.argv[2]) if len(sys.argv) > 2 else 3000000


def main():
    body = f"""open H90097
#eval do
  let mut n := Node.s 7
  let mut k := 0
  let mut r := 0
  while r < {NR2} do
    match F n with
    | none => IO.println s!"none {{k}}"; return
    | some n' =>
      k := k + 1
      match n with
      | .s x =>
        r := r + 1
        if r ≤ {NR1} || r % 1000 == 0 then IO.println s!"ret {{r}} X={{x + 6}} nodes={{k}}"
      | _ => pure ()
      n := n'
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], body)
    exe = "/tmp/orbit90097_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "orbit.c")], check=True)
    c1 = subprocess.run([exe, str(NR1), "1"], capture_output=True, text=True).stdout.splitlines()
    c2 = subprocess.run([exe, str(NR2), "1000"], capture_output=True, text=True).stdout.splitlines()
    cl = {}
    for l in c1 + c2:
        if l.startswith("ret "):
            w = l.split()
            cl[int(w[1])] = " ".join(w[:4])
    bad = n = 0
    for l in lines:
        w = l.split()
        if w[0] != "ret":
            bad += 1; print("Lean:", l); continue
        n += 1
        if cl.get(int(w[1])) != l:
            bad += 1
            print("MISMATCH Lean", l, "C", cl.get(int(w[1])))
            if bad > 5:
                break
    print(M, ":", n, "returns compared (every return to", NR1, ", every 1,000th to", NR2, ");", bad, "mismatches")


if __name__ == "__main__":
    main()
