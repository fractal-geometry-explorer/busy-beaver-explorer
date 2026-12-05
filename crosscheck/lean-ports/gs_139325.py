"""1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA: Lean `G` (lean/Map.lean; halts iff `orbitFrom (.s [] 3 []) n = none`
for some n) against the C port c/gs.c behind "no halt in the first 2.6·10^27 steps", and against `G` in py/gmap.py.

Lean iterates G from `.s [] 3 []` for N steps and prints, after each, the number of ones, of blocks, the mode, the
number of left blocks and the head block; `gs N v` prints the same after every step.  The full node is compared with
gmap.py for the first NPY steps.
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"
D = os.path.join(ROOT, "holdouts", M)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
NPY = 20000


def main():
    body = f"""open H139325
def sm (l : List Nat) : Nat := l.foldl (· + ·) 0
#eval do
  let mut x := Node.s [] 3 []
  for i in [1:{N + 1}] do
    match G x with
    | none => IO.println s!"HALT {{i}}"; return
    | some y =>
      x := y
      let (md, fs, b, rest) := match y with
        | .e fs b rest => ("e", fs, b, rest)
        | .s fs m rest => ("s", fs, m, rest)
      let full := if i ≤ {NPY} then s!" {{fs}} {{rest}}" else ""
      IO.println s!"{{i}} {{sm fs + b + sm rest}} {{fs.length + rest.length + 1}} {{md}} {{fs.length}} {{b}}{{full}}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], body)
    exe = "/tmp/gs_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "gs.c")], check=True)
    out = subprocess.run([exe, str(N), "v"], capture_output=True, text=True).stdout.splitlines()
    sys.path.insert(0, os.path.join(D, "py"))
    import gmap
    x = gmap.START
    bad = 0
    for i, (ll, cl) in enumerate(zip(lines, out), 1):
        p = ll.split(" ", 6)
        m = re.match(r"G-steps=(\d+) machine-steps=\d+ ones=(\d+) blocks=(\d+) mode=(\w) nf=(\d+) b=(\d+)", cl)
        if m is None or list(m.groups()) != p[:6]:
            bad += 1
            print("MISMATCH step", i, "lean", ll[:100], "C", cl[:140])
            break
        if i <= NPY:
            x = gmap.G(x)[0]
            fs, rest = [[int(t) for t in re.findall(r"\d+", g)] for g in re.findall(r"\[[^\]]*\]", p[6])]
            if (x[0], list(x[1]), x[2], list(x[3])) != (p[3], fs, int(p[5]), rest):
                bad += 1
                print("MISMATCH gmap step", i, x, ll[:100])
                break
    print(M, ":", min(len(lines), len(out)), "G steps against gs.c,", NPY, "nodes against gmap.py;", bad, "mismatches")


if __name__ == "__main__":
    main()
