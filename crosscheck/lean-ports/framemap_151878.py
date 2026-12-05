"""1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE: the Lean frame map `next` (lean/Phases.lean) and the rule map `op`
(lean/Tent.lean) against the C ports that carry the deep claims: c/framemap.c ("no halt in 2.9·10^21 frames"; its
cases are generated from the Lean files, and its sweep acceleration is not) and c/rounds.c ("no halt in 2·10^13
rules").

1. `framemap dump NF` (one case at a time) against Lean `next` iterated from `Ph.g 0 1`, every frame.
2. `framemap run NA EVERY` (with the sweep acceleration) checkpoints: the frame count and frame against Lean.
3. `rounds NR 1` (a checkpoint after every rule) against Lean `Tent.op` iterated from B(1, 0).
"""
import sys, os, re, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE"
D = os.path.join(ROOT, "holdouts", M)
NF = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
NA = int(sys.argv[2]) if len(sys.argv) > 2 else 3000000
NR = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
EVERY = 10   # f-frames between checkpoints


def main():
    subprocess.run(["gcc", "-O2", "-o", "/tmp/framemap_dt", os.path.join(D, "c", "framemap.c"), "-lm"], check=True)
    subprocess.run(["gcc", "-O2", "-o", "/tmp/rounds_dt", os.path.join(D, "c", "rounds.c"), "-lm"], check=True)
    # accelerated checkpoints: frames F, kind, vars
    out = subprocess.run(["/tmp/framemap_dt", "run", str(NA), str(EVERY)], capture_output=True, text=True).stdout
    cps = []
    for l in out.splitlines():
        m = re.match(r"(?:cp \S+|end) frames (\d+) .* frame (\w)((?: \d+)+) maxvar", l)
        if m:
            cps.append((int(m.group(1)), m.group(2) + m.group(3)))
    body = f"""open H151878
def fmtPh : Ph → String
  | .e l j r => s!"e {{l}} {{j}} {{r}}" | .E l j r => s!"E {{l}} {{j}} {{r}}" | .f l r => s!"f {{l}} {{r}}"
  | .F l r => s!"F {{l}} {{r}}" | .g j r => s!"g {{j}} {{r}}" | .h l m r => s!"h {{l}} {{m}} {{r}}"
  | .H l m r => s!"H {{l}} {{m}} {{r}}" | .i l m r => s!"i {{l}} {{m}} {{r}}" | .I l m r => s!"I {{l}} {{m}} {{r}}"
  | .k l m => s!"k {{l}} {{m}}" | .K l m => s!"K {{l}} {{m}}"
#eval do
  let ks := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut p := Ph.g 0 1
  let mut k := 0
  for t in ks do
    while k < t do
      if k < {NF} then IO.println s!"D {{k}} {{fmtPh p}}"
      match next p with
      | none => IO.println s!"none {{k}}"; return
      | some q => p := q; k := k + 1
    IO.println s!"A {{k}} {{fmtPh p}}"
#eval do
  let mut x := 1
  let mut y := 0
  for i in [0:{NR}] do
    match Tent.op x y with
    | none => IO.println s!"R none {{i}}"; return
    | some (a, b) => x := a; y := b; IO.println s!"R {{i + 1}} {{x}} {{y}}"
"""
    ks = sorted(set([NF] + [f for f, _ in cps]))
    lines = lean_lines(os.path.join(D, "lean"), ["Phases", "Tent"], body, inputs=[[k] for k in ks])
    dump = subprocess.run(["/tmp/framemap_dt", "dump", str(NF)], capture_output=True, text=True).stdout.splitlines()
    dump = [" ".join(l.split()[:-1]) for l in dump if l[:1].isdigit()]
    rr = subprocess.run(["/tmp/rounds_dt", str(NR), "1"], capture_output=True, text=True).stdout
    rr = [m.groups() for m in re.finditer(r"cp \S+ rules (\d+) steps .* B\((\d+), (\d+)\)", rr)]
    cpd = dict(cps)
    bad = nd = na = nr = 0
    for line in lines:
        w = line.split()
        if w[0] == "D":
            c = dump[nd] if nd < len(dump) else None
            nd += 1
            if c != " ".join(w[1:]):
                bad += 1
                print("MISMATCH dump frame", w[1], "lean", line, "C", c)
        elif w[0] == "A":
            f = int(w[1])
            if f in cpd:
                na += 1
                if cpd[f] != " ".join(w[2:]):
                    bad += 1
                    print("MISMATCH accelerated checkpoint", f, "lean", line, "C", cpd[f])
        elif w[0] == "R":
            c = rr[nr] if nr < len(rr) else None
            nr += 1
            if c is None or list(c) != w[1:]:
                bad += 1
                print("MISMATCH rule", w[1], "lean", line, "rounds", c)
        else:
            bad += 1
            print("UNEXPECTED", line)
        if bad > 10:
            break
    print(M, ":", nd, "frames against framemap dump,", na, "accelerated checkpoints (to frame", max(cpd) if cpd else 0,
          ") against framemap run,", nr, "rules against rounds;", bad, "mismatches")


if __name__ == "__main__":
    main()
