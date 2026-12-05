"""1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB and its sibling 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB: Lean `GA`
(lean/Map.lean, `halts_iff_fast`) against the C port c/vsa.c (SIB = 0 / 1) behind "no halt in the first
1.5·10^24 steps", and against `G(x, fast=True)` in py/vmap.py.

Lean iterates GA from `.v [1] []` for N steps and prints, after each, the number of ones, of left and right blocks
and the top block; `vsa N SIB v` prints the same after every step.  The full node is compared with vmap.py for the
first NPY steps (vmap.py is the sibling-0 port; for the sibling its SIB flag is set).
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

MS = {0: "1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB", 1: "1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB"}
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
NPY = 20000


def run(sib):
    M = MS[sib]
    D = os.path.join(ROOT, "holdouts", M)
    ns = re.search(r"^namespace (\w+)", open(os.path.join(D, "lean", "Map.lean")).read(), re.M).group(1)
    body = f"""open {ns}
#eval do
  let mut x := Node.v [1] []
  for i in [1:{N + 1}] do
    match GA x with
    | none => IO.println s!"HALT {{i}}"; return
    | some y =>
      x := y
      match y with
      | .v gs bs =>
        if i ≤ {NPY} then IO.println s!"{{i}} {{gs.foldl (· + ·) 0 + bs.foldl (· + ·) 0}} {{gs.length}} {{bs.length}} {{gs.headD 0}} {{gs}} {{bs}}"
        else IO.println s!"{{i}} {{gs.foldl (· + ·) 0 + bs.foldl (· + ·) 0}} {{gs.length}} {{bs.length}} {{gs.headD 0}}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], body)
    exe = "/tmp/vsa_difftest"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(ROOT, "holdouts", MS[0], "c", "vsa.c")], check=True)
    out = subprocess.run([exe, str(N), str(sib), "v"], capture_output=True, text=True).stdout.splitlines()
    sys.path.insert(0, os.path.join(ROOT, "holdouts", MS[0], "py"))
    import vmap
    vmap.SIB = bool(sib)
    x = vmap.START
    bad = 0
    for i, (ll, cl) in enumerate(zip(lines, out), 1):
        p = ll.split(" ", 5)
        m = re.match(r"macro-steps=(\d+) .* ones=(\d+) left-blocks=(\d+) right-blocks=(\d+) top=(\d+)", cl)
        if m is None or [int(v) for v in m.groups()] != [int(v) for v in p[:5]]:
            bad += 1
            print("MISMATCH", M, "step", i, "lean", ll[:120], "C", cl[:160])
            break
        if i <= NPY:
            x = vmap.G(x, fast=True)[0]
            gs, bs = re.findall(r"\[[^\]]*\]", p[5])
            if [list(x[0]), list(x[1])] != [eval(gs), eval(bs)]:
                bad += 1
                print("MISMATCH", M, "vmap step", i, x, ll[:120])
                break
    print(M, ":", min(len(lines), len(out)), "GA steps against vsa.c,", NPY, "nodes against vmap.py;", bad,
          "mismatches")
    return bad


if __name__ == "__main__":
    for sib in (0, 1):
        run(sib)
