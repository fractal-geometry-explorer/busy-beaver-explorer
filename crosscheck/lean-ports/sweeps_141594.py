"""1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF: the Lean block machine `mstep` / `mcost` / `mrun` (lean/Macro.lean,
lean/Reduce.lean with `halts_iff`; first gap at step 7, `init_gap`) against c/sweeps.c, the port behind "no halt in
the first 10^11 sweeps, 1.95*10^22 machine steps" (one sweep at a time, 128-bit step counts).

A sweep of sweeps.c is the macro steps from one gap with nothing on its right (`gap n ls []`) to the next.  sweeps.c
prints, with its verbose flag, the machine step at the end of every sweep, the number of blocks and the first three
(from the left); its final line lists all blocks.  Lean runs the macro machine from `m0` at step 7 and prints the
same.  Compared: every sweep up to NS (the first min(3, len) blocks: with fewer than three blocks sweeps.c prints a
stale buffer cell), and the whole block list at the end.

Finding: sweeps.c's step counts are one less than the machine's.  It starts its count at 6 at the first gap, which
the machine reaches after 7 steps (`init_gap`, kernel; also a direct run: 1110 B>0 at step 7, and the end of the
first sweep, 1 0 1111 0 B>0, at step 33, where sweeps.c says 32).  So the step count of every sweep is compared as
C + 1; the stated bound (no halt in the first 1.95*10^22 steps) is one step short of what the run shows, so it holds.
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF"
D = os.path.join(ROOT, "holdouts", M)
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 200000

BODY = r"""open H141594
#eval do
  let mut s : MS := m0
  let mut t := 7
  let mut sw := 0
  while sw < NS do
    match s with
    | .gap b ls rs =>
      let s' := mstep b ls rs
      t := t + mcost b rs
      s := s'
      match s' with
      | .gap n rest [] =>
        let row := (n :: rest).reverse
        IO.println s!"sweep {sw} steps {t} len {row.length} first {" ".intercalate ((row.take 3).map toString)}"
        sw := sw + 1
        if sw == NS then IO.println s!"blocks {" ".intercalate (row.map toString)}"
      | .gap _ _ _ => pure ()
      | .halt => IO.println "halt"; sw := NS
      | .stuck => IO.println "stuck"; sw := NS
    | _ => sw := NS
"""


def main():
    exe = "/tmp/sweeps141594_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "sweeps.c")], check=True)
    out = subprocess.run([exe, str(NS), "v"], capture_output=True, text=True).stdout.splitlines()
    want = []
    for l in out:
        w = l.split()
        if w[0] == "sweep":      # sweep S steps T arrival A len L first x y z
            n = min(3, int(w[7]))
            want.append(f"sweep {w[1]} steps {int(w[3]) + 1} len {w[7]} first {' '.join(w[9:9 + n])}")
        elif w[0] == "done":
            want.append("blocks " + l.split(":", 1)[1].strip())
    lines = lean_lines(os.path.join(D, "lean"), ["Reduce"], BODY.replace("NS", str(NS)))
    bad = 0
    if len(lines) != len(want):
        bad += 1; print("count mismatch", len(lines), len(want))
    for a, b in zip(lines, want):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", a[:150], "C", b[:150])
    print(M, ":", len(want) - 1, "sweeps (step count + 1, block count, first three blocks) and the final block list compared;",
          bad, "mismatches")


if __name__ == "__main__":
    main()
