"""bb6-1RB1RA_1RC1LB: Lean `superstep` (lean/Wave.lean; halts iff some N of the orbit from [1, 6] is a power of two,
`halts_iff_pow2'`) against the C port c/superrun.c behind "no halt in 2.7·10^49 steps".

1. Direct mode: `superrun -d -c FILE 1 -S 3000` writes the tape P after every super step; Lean `superstep` iterated
   from [1, 6] must give the same P at every one of the 3,000.
2. Table mode (the accelerated run that made the bound): every "left S ... d1 D m M" line of `superrun -S 30000000` (a
   return of the wave to the left end) must be a super step where the Lean orbit's list grows, with M blocks and
   D = N div 2^(m-1) for the N and m before that step, and the Lean orbit must have no other such step up to 30,000,000.
"""
import sys, os, subprocess, re, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

D = os.path.join(ROOT, "bb6-1RB1RA_1RC1LB")
NDIRECT, NTABLE = 3000, 30000000


def main():
    body = f"""open BB6b
#eval do
  let mut P : List Nat := [1, 6]
  for s in [1:{NTABLE + 1}] do
    match superstep P with
    | none => IO.println s!"HALT {{s}}"; return
    | some P' =>
      if s ≤ {NDIRECT} then IO.println s!"P {{s}} {{P'}}"
      else if P'.length > P.length then IO.println s!"G {{s}} {{P'}} {{P}}"
      P := P'
"""
    ns = re.search(r"^namespace (\w+)", open(os.path.join(D, "lean", "Wave.lean")).read(), re.M).group(1)
    body = body.replace("open BB6b", f"open {ns}")
    lines = lean_lines(os.path.join(D, "lean"), ["Wave"], body)
    exe = "/tmp/superrun_difftest"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "superrun.c"), "-lm"], check=True)
    lean_P, lean_grow = {}, {}
    prev_len = 2
    for x in lines:
        t, s, rest = x.split(" ", 2)
        Ps = [[int(v) for v in re.findall(r"\d+", grp)] for grp in re.findall(r"\[[^\]]*\]", rest)]
        if t == "P":
            lean_P[int(s)] = Ps[0]
            if len(Ps[0]) > prev_len:
                lean_grow[int(s)] = (Ps[0], lean_P.get(int(s) - 1, [1, 6]))
            prev_len = len(Ps[0])
        elif t == "G":
            lean_grow[int(s)] = (Ps[0], Ps[1])
        else:
            raise SystemExit("Lean orbit halts: " + x)
    bad = 0
    with tempfile.NamedTemporaryFile("r", suffix=".txt") as f:
        subprocess.run([exe, "-d", "-S", str(NDIRECT), "-c", f.name, "1"], check=True, capture_output=True)
        c_P = {int(l.split()[0]): [int(v) for v in l.split()[2:]] for l in open(f.name) if l.strip()}
    for s in range(1, NDIRECT + 1):
        if c_P.get(s) != lean_P[s]:
            bad += 1
            if bad < 5:
                print("MISMATCH direct S", s, "lean", lean_P[s], "C", c_P.get(s))
    out = subprocess.run([exe, "-S", str(NTABLE)], capture_output=True, text=True).stdout
    c_left = {}
    for l in out.splitlines():
        m = re.match(r"left S (\d+) T \d+ d1 (\d+) m (\d+)", l)
        if m:
            c_left[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    for s in sorted(set(c_left) | set(lean_grow)):
        if s not in c_left or s not in lean_grow:
            bad += 1
            print("MISMATCH left-end return at S", s, "lean", s in lean_grow, "C", s in c_left)
            continue
        P, Q = lean_grow[s]          # after and before the super step
        N = 10 + sum(q << (len(Q) - 1 - i) for i, q in enumerate(Q))
        if c_left[s] != (N >> (len(Q) - 1), len(P)):
            bad += 1
            print("MISMATCH at left return S", s, "lean P", P, "C (d1, m)", c_left[s])
    print("bb6-1RB1RA_1RC1LB:", NDIRECT, "direct super steps and", len(c_left), "left-end returns to S =", NTABLE,
          "compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
