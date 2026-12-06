"""1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE: the Lean node map `F` (lean/Map.lean, `halts_from`; `inner` is one
sweep) against c/fast.c (its `dump` mode), the port behind "no halt in 10^11 operations of the map".

fast.c lists the visits T(c, a, b) (c = -1 for no bracket) and folds a bracket with a = 1 into the block
(T(c, 1, b) = T(none, 2, c + b + 1), an equality of tapes); Lean's orbit also has the nodes `rs n` (a sweep with no
visit in between), which are skipped here.  Compared: the visit after every visit up to N1, and every 100th up to
N2, from T(none, 2, 0) (step 7).
"""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 60000

BODY = r"""open H21883
#eval do
  let mut v : Option Node := some (.vis none 2 0)
  let mut k := 0
  while k < N2 do
    match v with
    | none => IO.println "halt"; k := N2
    | some (.rs n) => v := F (.rs n)
    | some (.vis c a b) =>
      let cc : Int := match c with | some x => x | none => -1
      if k < N1 || k % 100 == 0 then IO.println s!"{k} {cc} {a} {b}"
      k := k + 1
      v := F (.vis c a b)
"""


def main():
    exe = "/tmp/fast21883_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "fast.c")], check=True)
    out = subprocess.run([exe, str(10 ** 15), "dump", str(N2)], capture_output=True, text=True).stdout.splitlines()
    want = [f"{k} {l}" for k, l in enumerate(out) if k < N1 or k % 100 == 0]
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], BODY.replace("N1", str(N1)).replace("N2", str(N2)))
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
