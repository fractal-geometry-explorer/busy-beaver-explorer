"""1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD: the Lean phase map `next` (lean/Phases.lean) against c/psq.c, its
transcription into C behind "10^11 phases, no halt".

`psq N 0 CK trace NT` prints every phase below NT and, at the end, the phase after N; Lean iterates `next` from
`PS 0 2` and prints the same.  Compared: every phase below NT, and the phase after each N in BIG.
"""
import sys, os, re, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD"
D = os.path.join(ROOT, "holdouts", M)
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
BIG = [int(float(x)) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [10 ** 6, 3 * 10 ** 6, 10 ** 7]


def main():
    body = f"""open H149707
def fmtPh : Ph → String
  | .ps a c => s!"ps {{a}} {{c}}" | .q R m c => s!"q {{R}} {{m}} {{c}}"
#eval do
  let mut p := Ph.ps 0 2
  for i in [0:{BIG[-1] + 1}] do
    if i < {NT} || {" || ".join(f"i = {b}" for b in BIG)} then IO.println s!"{{i}} {{fmtPh p}}"
    match next p with
    | none => IO.println s!"none {{i}}"; return
    | some q => p := q
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Phases"], body)
    lean = {}
    for l in lines:
        i, _, rest = l.partition(" ")
        if i == "none":
            print("Lean: none at phase", rest)
            continue
        lean[int(i)] = rest
    exe = "/tmp/psq_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "psq.c")], check=True)
    bad = n = 0
    with tempfile.TemporaryDirectory() as td:
        out = subprocess.run([exe, str(NT), "0", os.path.join(td, "ck"), "trace", str(NT)], capture_output=True,
                             text=True, cwd=td).stdout.splitlines()
        for l in out:
            w = l.split()
            if not w[0].isdigit():
                continue
            n += 1
            if lean.get(int(w[0])) != " ".join(w[1:]):
                bad += 1
                print("MISMATCH phase", w[0], "C", l, "Lean", lean.get(int(w[0])))
        for b in BIG:
            out = subprocess.run([exe, str(b), "0", os.path.join(td, "ck" + str(b))], capture_output=True, text=True,
                                 cwd=td).stdout
            m = re.search(r"no halt: (PS|Q) (\d+) (\d+) (\d+);", out)
            c = None if m is None else ("ps %s %s" % (m.group(2), m.group(4)) if m.group(1) == "PS"
                                        else "q %s %s %s" % m.groups()[1:])
            n += 1
            if c != lean.get(b):
                bad += 1
                print("MISMATCH after", b, "phases: C", out.strip()[-200:], "Lean", lean.get(b))
    print(M, ":", n, "phases compared (every phase below", NT, "and the phase after", BIG, ");", bad, "mismatches")


if __name__ == "__main__":
    main()
