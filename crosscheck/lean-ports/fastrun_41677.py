"""1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: Lean `sweep` (lean/Macro.lean; `halts_iff`: halts iff `orbit k = none`
for some k) against the run-length port py/fastrun.py behind "no halt in the first 10^4000 steps" (which applies
many visits at once: a target eating its neighbour, eating runs of equal blocks, the front target, draining).

Lean iterates `sweep` from [1] (visit 1) and prints the block list at chosen visits; fastrun's RLE([1], visits=1)
is run to the same visit with `run(maxv=V)`.  Lean lists are nearest first, fastrun's front first; zero blocks at
the front are dropped on both sides.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import fastrun  # noqa: E402

VS = list(range(1, 2001)) + [3000, 5000, 10 ** 4, 3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6, 2 * 10 ** 6]


def main():
    body = """open H41677
#eval do
  let vs := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut x : List Nat := [1]
  let mut v := 1
  for t in vs do
    while v < t do
      match sweep x with
      | none => IO.println s!"HALT {v}"; return
      | some y => x := y; v := v + 1
    IO.println s!"{v} {x}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Macro"], body, inputs=[[v] for v in VS])
    bad = 0
    g = fastrun.RLE([1], steps=1, visits=1)
    for line in lines:
        v, rest = line.split(" ", 1)
        v = int(v)
        lb = [int(t) for t in rest.strip("[]").split(", ") if t != ""][::-1]
        while lb and lb[0] == 0:
            lb.pop(0)
        g.run(maxv=v)
        pb = g.blocks()
        while pb and pb[0] == 0:
            pb.pop(0)
        if g.v != v or pb != lb:
            bad += 1
            print("MISMATCH at visit", v, "lean", lb[:12], "fastrun", g.v, pb[:12])
            break
    print(M, ":", len(lines), "visits compared (to visit", VS[-1], "),", bad, "mismatches")


if __name__ == "__main__":
    main()
