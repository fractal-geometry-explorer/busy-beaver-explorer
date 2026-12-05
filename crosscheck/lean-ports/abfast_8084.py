"""1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC: Lean `op` (lean/Rules.lean, the rules on A(a, b); `halts_iff_rules`)
against the C port c/abfast.c (up to 48 visits at once, blocks guessed from a double and checked) behind the halt
at visit 79,859,656,218,973 and the bounds before it.

From A(2, 9) and from six logged states of c/abfast_log.txt (where a + b is near 10^14 and abfast takes blocks of
32 to 48 visits), Lean iterates `op` one visit at a time for W visits and prints A(a, b) every E visits; abfast is
resumed from the same state (`abfast N E i0 a b`) and its "prog" lines are compared.  Last, from the logged visit
A(139754396279488, 139754396279492) both must halt (b = 3) at the next visit but one.
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC"
D = os.path.join(ROOT, "holdouts", M)
W = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
E = 100000


def main():
    log = [l for l in open(os.path.join(D, "c", "abfast_log.txt")) if l.startswith("prog")]
    starts = [(0, 2, 9)]
    for l in log[1::13][:6]:
        i, a, b = map(int, re.findall(r"=(\d+)", l)[:3])
        starts.append((i, a, b))
    body = f"""open H8084
#eval do
  for s in (← readInputs INPUTS) do
    match s with
    | [i0, a0, b0] =>
      let mut x := (a0, b0)
      for k in [1:{W + 1}] do
        match op x with
        | none => IO.println s!"{{i0}} HALT {{i0 + k - 1}} {{x.1}} {{x.2}}"; break
        | some y =>
          x := y
          if k % {E} = 0 then IO.println s!"{{i0}} {{i0 + k}} {{x.1}} {{x.2}}"
    | _ => pure ()
"""
    near = (79859656218973, 139754396279488, 139754396279492)
    lines = lean_lines(os.path.join(D, "lean"), ["Rules"], body, inputs=[list(s) for s in starts + [near]])
    exe = "/tmp/abfast_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "abfast.c"), "-lm"], check=True)
    bad = n = 0
    for (i0, a0, b0) in starts + [near]:
        lean = [l.split()[1:] for l in lines if l.split()[0] == str(i0)]
        out = subprocess.run([exe, str(i0 + W), str(E), str(i0), str(a0), str(b0)] if i0 else [exe, str(W), str(E)],
                             capture_output=True, text=True).stdout
        prog = [re.findall(r"=(\d+)", l)[:3] for l in out.splitlines() if l.startswith("prog")]
        halt = re.search(r"HALT at i=(\d+) a=(\d+)", out)
        if halt:
            ok = len(lean) == 1 and lean[0][0] == "HALT" and lean[0][1] == halt.group(1) and lean[0][2] == halt.group(2)
            n += 1
        else:
            ok = prog[:len(lean)] == lean and len(lean) == W // E
            n += len(lean)
        if not ok:
            bad += 1
            print("MISMATCH from", i0, a0, b0, "lean", lean[:3], "abfast", prog[:3], halt and halt.group(0))
    print(M, ":", len(starts), "segments of", W, "visits (", n, "states compared ) and the halt;", bad, "mismatches")


if __name__ == "__main__":
    main()
