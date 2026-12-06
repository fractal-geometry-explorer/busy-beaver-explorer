"""1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA: the Lean visit map `visit` (lean/Visit.lean) against the run-stack
simulator py/runstack.py with its bulk sweeps, the port behind "100,000 epochs without a halt" (`py/visit.py epochs`).

Lean iterates `visit` from l0 = [12, 1^9] and prints the list (as runs a^m) at every visit.  The simulator runs from
the blank tape; at each of its visits (from the one whose list is l0) it applies `sweep` as `visit.py epochs` does,
which jumps k visits at once, so the visit index advances by 1 + k.  The lists are compared at every visit the
simulator stops at, up to NV visits, once without the sweeps (every visit) and once with them.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA"
D = os.path.join(ROOT, "holdouts", M)
NV = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
L0 = [12] + [1] * 9


def rle_runs(R):
    """the runs of the simulator's stack R (farthest first in R) as 'a^m' text, adjacent equal entries merged"""
    out = []
    for a, m in reversed(R):
        if out and out[-1][0] == a:
            out[-1][1] += m
        else:
            out.append([a, m])
    return " ".join(f"{a}^{m}" for a, m in out)


def sim_visits(sweep):
    sys.path.insert(0, os.path.join(D, "py"))
    from runstack import Sim
    s = Sim()
    idx = None
    res = {}
    while idx is None or idx <= NV:
        if s.at_visit():
            if idx is None and rle_runs(s.R) == "12^1 1^9":
                idx = 0
            if idx is not None:
                res[idx] = rle_runs(s.R)
                idx += 1 + (s.sweep() if sweep else 0)   # the next visit the simulator stops at
        if not s.step():
            res["halt"] = idx
            break
    return res


def main():
    body = f"""open H175628
def rleStr (l : List Nat) : String := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for x in l do
    match out.back? with
    | some (a, m) => if a = x then out := out.pop.push (a, m + 1) else out := out.push (x, 1)
    | none => out := out.push (x, 1)
  return " ".intercalate (out.toList.map (fun (p : Nat × Nat) => s!"{{p.1}}^{{p.2}}"))
#eval do
  let mut l : List Nat := [12, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  for i in [0:{NV + 1}] do
    IO.println s!"{{i}}: {{rleStr l}}"
    match visit l with
    | none => IO.println s!"none {{i}}"; return
    | some l' => l := l'
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Visit"], body)
    bad = 0
    for sweep in (False, True):
        b, n, halt = compare(lines, sim_visits(sweep))
        bad += b
        print(M, ":", n, "visits compared (to visit", NV, ") between Lean visit and runstack",
              "with sweeps" if sweep else "one visit at a time", ";", "simulator halt" if halt else "no halt", ";", b,
              "mismatches")


def compare(lines, res):
    bad = n = 0
    for line in lines:
        i, _, txt = line.partition(": ")
        if i.startswith("none"):
            bad += 1; print("Lean halts", line); continue
        i = int(i)
        if i in res:
            n += 1
            if res[i] != txt:
                bad += 1
                print("MISMATCH visit", i, "lean", txt[:200], "sim", res[i][:200])
                if bad > 5:
                    break
    return bad, n, "halt" in res


if __name__ == "__main__":
    main()
