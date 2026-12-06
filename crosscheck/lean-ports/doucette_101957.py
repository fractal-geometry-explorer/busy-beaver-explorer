"""1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD: Doucette's map `F` / `Fit` (lean/Collatz.lean, with `halts_iff_pow2`)
against c/doucette.c, the multi-precision port behind "no power of two in the first 3*10^6 terms".

doucette.c prints the first terms in full and, every EVERY terms, the bit length and the largest v so far.  A copy
is compiled with one added line that also prints the low 64 bits of the term there (the map code is untouched; the
script checks that only that line is added).  Lean iterates `F` from 6 and prints the same.  Compared: every term
(low 64 bits, bit length) up to N1, every 1,000th up to N2, and the largest v so far at each of them.
"""
import sys, os, subprocess, difflib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 300000

ANCHOR = "        if ((k + 1) % every == 0) {\n"
ADD = ('        if ((k + 1) % every == 0 && getenv("DT_LOW")) { int tp = 63 - __builtin_clzll(d[n - 1]); '
       'printf("L %lld %llu %zu %d\\n", k + 1, (unsigned long long)d[0], 64 * (n - 1) + tp + 1, maxv); }\n')

BODY = r"""open H101957
#eval do
  let mut x : Nat := 6
  let mut maxv := 0
  for k in [1:N2+1] do
    let v := v2 x
    if v > maxv then maxv := v
    x := F x
    if k ≤ N1 || k % 1000 == 0 then IO.println s!"L {k} {x % 2^64} {Nat.log2 x + 1} {maxv}"
"""


def c_lines(every, n):
    src = open(os.path.join(D, "c", "doucette.c")).read()
    assert src.count(ANCHOR) == 1
    new = src.replace(ANCHOR, ADD + ANCHOR)
    d = [l for l in difflib.unified_diff(src.splitlines(), new.splitlines(), lineterm="", n=0)
         if l[:1] in "+-" and not l.startswith(("+++", "---"))]
    assert len(d) == 1 and d[0].startswith("+"), d
    open("/tmp/doucette101957_dt.c", "w").write(new)
    subprocess.run(["gcc", "-O2", "-o", "/tmp/doucette101957_dt", "/tmp/doucette101957_dt.c"], check=True)
    out = subprocess.run(["/tmp/doucette101957_dt", str(n), str(every)], capture_output=True, text=True,
                         env=dict(os.environ, DT_LOW="1")).stdout
    return [l for l in out.splitlines() if l.startswith("L ")]


def main():
    want = {}
    for l in c_lines(1, N1) + c_lines(1000, N2):
        want[int(l.split()[1])] = l
    lines = lean_lines(os.path.join(D, "lean"), ["Collatz"], BODY.replace("N1", str(N1)).replace("N2", str(N2)))
    bad = 0
    for l in lines:
        if want.get(int(l.split()[1])) != l:
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", l, "C", want.get(int(l.split()[1])))
    if len(lines) != N1 + (N2 - N1) // 1000:
        bad += 1; print("count mismatch", len(lines))
    print(M, ":", len(lines), "terms compared (every term to", N1, ", every 1,000th to", N2, ");", bad, "mismatches")


if __name__ == "__main__":
    main()
