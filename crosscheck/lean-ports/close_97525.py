"""1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD: the Lean maps of lean/Jump.lean (`jump`) and lean/Close.lean
(`cpass`, iterated by `orb`) against the C ports c/frun.c ("no halt in the first 8.1·10^29 steps", the jump map)
and c/crun.c (2.0·10^34 steps, the closed map with growth runs from residue tables).

1. `frun trace N`: after every jump the frame and the frame count; Lean `jump` iterated from z(0, 0, 2).
2. `crun lean K`: the state and frames after exactly K closed passes from y(3, 0, 5); Lean `orb (.y 3 0 5) K`.
   (`orb_frames` in lean/Close.lean already checks K = 10^8 by native_decide; this adds the K below.)
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD"
D = os.path.join(ROOT, "holdouts", M)
NJ = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
KS = list(range(1, 101)) + [200, 500, 1000, 3000, 10000, 30000, 100000, 300000, 1000000]


def main():
    body = f"""open H97525
def fmtPh : Ph → String
  | .z l j r => s!"z {{l}} {{j}} {{r}}" | .y l j r => s!"y {{l}} {{j}} {{r}}" | .w l j r => s!"w {{l}} {{j}} {{r}}"
  | .u l j r => s!"u {{l}} {{j}} {{r}}" | .Z l j r => s!"Z {{l}} {{j}} {{r}}" | .Y l j r => s!"Y {{l}} {{j}} {{r}}"
  | .W l j r => s!"W {{l}} {{j}} {{r}}" | .U l j r => s!"U {{l}} {{j}} {{r}}"
#eval do
  let mut p := Ph.z 0 0 2
  let mut f := 0
  for _ in [0:{NJ}] do
    match jump p with
    | none => IO.println "J none"; return
    | some (q, n) => p := q; f := f + n; IO.println s!"J {{f}} {{fmtPh p}}"
#eval do
  let ks := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut p := Ph.y 3 0 5
  let mut f := 0
  let mut k := 0
  for t in ks do
    while k < t do
      match cpass p with
      | .go q n => p := q; f := f + n; k := k + 1
      | _ => IO.println s!"C none {{k}}"; return
    IO.println s!"C {{k}} {{fmtPh p}} {{f}}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Close"], body, inputs=[[k] for k in KS])
    for src, exe in (("frun.c", "/tmp/frun_dt"), ("crun.c", "/tmp/crun_dt")):
        subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", src)], check=True)
    tr = subprocess.run(["/tmp/frun_dt", "trace", str(NJ)], capture_output=True, text=True).stdout.splitlines()
    tr = [l.split() for l in tr if not l.startswith("END")]
    bad = nj = nc = 0
    for line in lines:
        w = line.split()
        if w[0] == "J":
            c = tr[nj]
            nj += 1
            # frun: frames steps t a b c ; Lean: frames t a b c
            if [w[1]] + w[2:] != [c[0]] + c[2:]:
                bad += 1
                print("MISMATCH jump", nj, "lean", line, "frun", " ".join(c))
                if bad > 5:
                    break
        else:
            k = w[1]
            out = subprocess.run(["/tmp/crun_dt", "lean", k], capture_output=True, text=True).stdout
            m = re.search(r"some \(\.(\w) (\d+) (\d+) (\d+), (\d+)\)", out)
            nc += 1
            if m is None or list(m.groups()) != w[2:6] + [w[6]]:
                bad += 1
                print("MISMATCH closed passes", k, "lean", line, "crun", out.strip().splitlines()[-1])
    print(M, ":", nj, "jumps against frun and", nc, "closed-pass counts (to", KS[-1], ") against crun;", bad, "mismatches")


if __name__ == "__main__":
    main()
