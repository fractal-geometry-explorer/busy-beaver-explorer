"""1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF and its twin 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF: Lean `next`
(lean/Wave.lean of each; `halts_iff`: halts iff `iter k = none` for some k) against py/fast.py behind "no halt in the
first 9·10^52 steps" (the digits below a wave memoized, Hashlife style, one jump per visit of the left end) and
py/model.py (one cycle at a time).

Lean iterates `next` from [26, 13, 9, 6] for NC cycles and prints the digits at every cycle count where fast.py
has an event (a wave beyond the current digits) and at every cycle up to 3,000; compared with fast.events and
model.cycle.  The Lean map has no step counts, so only the digits are compared (TWIN changes only the costs).
"""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

MS = ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF"]
NC = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000


def main():
    for twin, M in enumerate(MS):
        D = os.path.join(ROOT, "holdouts", M)
        os.environ["TWIN"] = "1" if twin else "0"
        sys.path.insert(0, os.path.join(D, "py"))
        for mod in ("model", "fast"):
            sys.modules.pop(mod, None)
        import model, fast
        evs = []
        for cyc, steps, a, new in fast.events(model.FIRST, 10 ** 6):
            if cyc > NC or new is None:
                break
            evs.append((cyc, new))
        want = sorted(set(range(1, 3001)) | {c for c, _ in evs})
        ns = re.search(r"^namespace (\w+)", open(os.path.join(D, "lean", "Wave.lean")).read(), re.M).group(1)
        body = f"""open {ns}
#eval do
  let ks := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut x : List Nat := [26, 13, 9, 6]
  let mut k := 0
  for t in ks do
    while k < t do
      match next x with
      | none => IO.println s!"HALT {{k}}"; return
      | some y => x := y; k := k + 1
    IO.println s!"{{k}} {{x}}"
"""
        lines = lean_lines(os.path.join(D, "lean"), ["Wave"], body, inputs=[[k] for k in want])
        lean = {int(l.split(" ", 1)[0]): [int(t) for t in re.findall(r"\d+", l.split(" ", 1)[1])] for l in lines}
        bad = 0
        ds = list(model.FIRST)
        for i in range(1, 3001):
            ds = list(model.cycle(ds)[0])
            if lean.get(i) != ds:
                bad += 1
                print("MISMATCH model cycle", i, lean.get(i), ds)
                break
        for c, new in evs:
            if lean.get(c) != list(new):
                bad += 1
                print("MISMATCH fast.py event at cycle", c, lean.get(c), new)
                break
        print(M, ":", 3000, "cycles against model.py and", len(evs), "fast.py events (to cycle", evs[-1][0], ") ;",
              bad, "mismatches")
        sys.path.pop(0)


if __name__ == "__main__":
    main()
