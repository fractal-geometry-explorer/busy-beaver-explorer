"""The four "two blocks take turns doubling" machines: Lean `next` (lean/Phases.lean of each; `halts_iff`) against
tools/c/doubling_phases.c, the case-by-case transcription behind "no halt in 10^11 phases".

For each machine Lean iterates `next` from its start phase and prints every phase up to NT and the phase at a few
larger counts; `doubling_phases MACH N 1 CK NT` prints every phase below NT (trace) and the state after N phases.
The C 'a' kind is Lean's `.a` (machines 1, 3) or `.r` (machines 2, 4); its third field is only meaningful for `q`.
"""
import sys, os, re, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

MS = {1: ("1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE", "a 0 0"), 2: ("1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE", "r 0 2"),
      3: ("1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE", "a 0 0"), 4: ("1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE", "r 0 2")}
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
BIG = [int(float(x)) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [10 ** 5, 3 * 10 ** 5, 10 ** 6]


def fmt(kind, nums):
    k = "a" if kind in "ar" else kind
    return " ".join([k] + nums[:3 if k == "q" else 2])


def main():
    exe = "/tmp/dph_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(ROOT, "tools", "c", "doubling_phases.c")], check=True)
    for no, (M, start) in MS.items():
        D = os.path.join(ROOT, "holdouts", M)
        ns = re.search(r"^namespace (\w+)", open(os.path.join(D, "lean", "Phases.lean")).read(), re.M).group(1)
        k0, a0, b0 = start.split()
        body = f"""open {ns}
def fmtPh : Ph → String
  | .e x z => s!"e {{x}} {{z}}" | .q m j t => s!"q {{m}} {{j}} {{t}}" | {"." + k0} x y => s!"a {{x}} {{y}}"
#eval do
  let mut p := Ph.{k0} {a0} {b0}
  for i in [1:{BIG[-1] + 1}] do
    match next p with
    | none => IO.println s!"HALT {{i}}"; return
    | some q =>
      p := q
      if i < {NT} || {" || ".join(f"i = {b}" for b in BIG)} then IO.println s!"{{i}} {{fmtPh p}}"
"""
        lines = lean_lines(os.path.join(D, "lean"), ["Phases"], body)
        lean = {int(l.split(" ", 1)[0]): l.split(" ", 1)[1] for l in lines}
        bad = 0
        with tempfile.TemporaryDirectory() as td:
            out = subprocess.run([exe, str(no), str(NT), "1", os.path.join(td, "ck"), str(NT)], capture_output=True,
                                 text=True, cwd=td).stdout.splitlines()
            for l in out:
                w = l.split()
                if len(w) == 6 and w[0].isdigit() and int(w[0]) >= 1:
                    i = int(w[0])
                    if lean.get(i) != fmt(w[1], w[2:5]):
                        bad += 1
                        if bad < 5:
                            print("MISMATCH", M, "phase", i, "lean", lean.get(i), "C", l)
            for b in BIG:
                o = subprocess.run([exe, str(no), str(b), str(10 ** 12), os.path.join(td, f"ck{b}")], capture_output=True,
                                   text=True, cwd=td).stdout
                m = re.search(r"state (\w) (\d+) (\d+) (\d+)", o)
                if lean.get(b) != fmt(m.group(1), list(m.groups()[1:])):
                    bad += 1
                    print("MISMATCH", M, "after", b, "phases: lean", lean.get(b), "C", m.group(0))
        print(M, ": every phase below", NT, "and the states after", BIG, "phases;", bad, "mismatches")


if __name__ == "__main__":
    main()
