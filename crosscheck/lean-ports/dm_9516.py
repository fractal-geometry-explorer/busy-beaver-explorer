"""1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---: Lean `DM.next` (lean/DMMap.lean, `deepmind_halts_iff`) against the C
ports c/far.c and c/fast.c behind "no halt in 1.81·10^24 steps of the map" (fast.c jumps runs of left steps and
sweeps with the affine tables of lean/Batch.lean).

Lean iterates `next` from `start` and prints the state C(m, k, b) and the number of map steps n at chosen walls (a
wall is an application of the clause C(m, k, 0) -> C(m+1, 0, 2k+2)); `STOPW=W fast` stops at wall W and prints m, k,
b and n (n as a double).  Compared: m, k, b exactly, n to the printed precision.
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---"
D = os.path.join(ROOT, "holdouts", M)
WS = list(range(1, 301)) + [500, 1000, 2000, 3000, 5000, 8000]


def main():
    body = """open H9516 DM
#eval do
  let ws := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut s := start
  let mut n := 0
  let mut w := 0
  for t in ws do
    while w < t do
      match next s with
      | none => IO.println s!"HALT {n}"; return
      | some s' =>
        n := n + 1
        match s with
        | .C _ _ 0 => w := w + 1
        | _ => pure ()
        s := s'
    match s with
    | .C m k b => IO.println s!"{w} {n} {m} {k} {b}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["DMMap"], body, inputs=[[w] for w in WS])
    exe = "/tmp/dmfast_difftest"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "fast.c"), "-lm"], check=True)
    bad = 0
    for line in lines:
        w, n, m, k, b = map(int, line.split())
        out = subprocess.run([exe, "100"], capture_output=True, text=True, env=dict(os.environ, STOPW=str(w))).stdout
        e = re.search(r"END n=(\S+) .*walls=(\d+) .* m=(\d+) k=(\d+) b=(\d+)", out)
        cn, cw, cm, ck, cb = float(e.group(1)), *map(int, e.groups()[1:])
        if (cw, cm, ck, cb) != (w, m, k, b) or abs(cn - n) > 1e-3 * n + 0.5:
            bad += 1
            print("MISMATCH at wall", w, "lean n m k b", n, m, k, b, "fast.c", e.group(0))
    print(M, ":", len(lines), "walls compared (to wall", WS[-1], "),", bad, "mismatches")


if __name__ == "__main__":
    main()
