"""1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE: the Lean macro step `pstep` (lean/Macro.lean) against `closed` of
py/macro.py, the closed form (position and step count) that `macro.py far 1e5` iterates for "10^5 rounds without a
halt".  The step-count formula is proved nowhere; `macro.py check` compares it with a Python transcription of
`pstep`, and this compares it with Lean's own evaluation.

Compared: `pstep n` for 1 <= n <= NP, and along the orbit of 4 for NO rounds (n reaching about 2^(0.66·NO)).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

sys.set_int_max_str_digits(0)
M = "1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE"
D = os.path.join(ROOT, "holdouts", M)
NP = int(float(sys.argv[1])) if len(sys.argv) > 1 else 100000
NO = int(float(sys.argv[2])) if len(sys.argv) > 2 else 3000


def main():
    sys.path.insert(0, os.path.join(D, "py"))
    import macro
    body = f"""open H50372
def fmtOut : Out → String
  | .go n t => s!"go {{n}} {{t}}" | .halt _ => "halt" | _ => "unknown"
#eval do
  for n in [1:{NP + 1}] do
    IO.println s!"P {{n}} {{fmtOut (pstep n)}}"
  let mut n := 4
  for k in [0:{NO}] do
    match pstep n with
    | .go n' t => IO.println s!"O {{k}} {{n}} go {{n'}} {{t}}"; n := n'
    | o => IO.println s!"O {{k}} {{n}} {{fmtOut o}}"; return
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Macro"], body)
    bad = np_ = no = 0
    for l in lines:
        w = l.split()
        n = int(w[1] if w[0] == "P" else w[2])
        c = macro.closed(n)
        mine = w[2:] if w[0] == "P" else w[3:]
        if w[0] == "P":
            np_ += 1
        else:
            no += 1
        if list(map(str, c)) != mine:
            bad += 1
            print("MISMATCH", l[:200], "closed", str(c)[:200])
            if bad > 5:
                break
    print(M, ":", np_, "values of pstep n (n <= ", NP, ") and", no, "orbit rounds from 4 against macro.closed;",
          bad, "mismatches")


if __name__ == "__main__":
    main()
