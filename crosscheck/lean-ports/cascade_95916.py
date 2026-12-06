"""1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---: the Lean cascade map `F` / `orbit` (lean/Cascade.lean, with `halts_iff`)
against c/cascade.c, the port behind "no halt in 6*10^10 rounds".

cascade.c prints only statistics, so a copy of it is compiled with one change: its report line also prints the
whole list (the map code is untouched; the script checks that the copy differs from c/cascade.c in that line only).
Compared: the list after every map step up to N1 and after every 1,000th up to N2, from (1, 1).
"""
import sys, os, subprocess, difflib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 10000000

OLD = '"carry there %lld\\n", it, k, s, mx, ends, minodd);'
NEW = '"carry there %lld\\n", it, k, s, mx, ends, minodd); printf("L %lld", it); for (int j = 0; j < k; j++) printf(" %lld", ns[j]); printf("\\n");'

BODY = r"""open H95916
#eval do
  let mut o : Option (List Nat) := some [1, 1]
  for t in [1:N2+1] do
    o := o.bind F
    if t ≤ N1 || t % 1000 == 0 then
      match o with
      | some l => IO.println s!"L {t} {" ".intercalate (l.map toString)}"
      | none => IO.println s!"L {t} none"
"""


def c_lines(every, n, src=None):
    src = src or open(os.path.join(D, "c", "cascade.c")).read()
    assert src.count(OLD) == 1
    new = src.replace(OLD, NEW)
    diff = [l for l in difflib.unified_diff(src.splitlines(), new.splitlines(), lineterm="", n=0)
            if l[:1] in "+-" and not l.startswith(("+++", "---"))]
    assert len(diff) == 2, diff
    path = "/tmp/cascade95916_dump.c"
    open(path, "w").write(new)
    subprocess.run(["gcc", "-O2", "-o", "/tmp/cascade95916_dump", path], check=True)
    out = subprocess.run(["/tmp/cascade95916_dump", str(n), str(every)], capture_output=True, text=True).stdout
    return [l for l in out.splitlines() if l.startswith("L ")]


def main():
    want = {}
    for l in c_lines(1, N1) + c_lines(1000, N2):
        want[int(l.split()[1])] = l
    body = BODY.replace("N1", str(N1)).replace("N2", str(N2))
    lines = lean_lines(os.path.join(D, "lean"), ["Cascade"], body)
    bad = 0
    for l in lines:
        t = int(l.split()[1])
        w = want.get(t)
        if w is None or l.split() != w.split():
            bad += 1
            if bad <= 5:
                print("MISMATCH step", t, "Lean", l[:150], "C", str(w)[:150])
    print(M, ":", len(lines), "lists compared (every map step to", N1, ", every 1,000th to", N2, ");", bad, "mismatches")


if __name__ == "__main__":
    main()
