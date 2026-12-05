"""tools/c/redmaps.c against the Lean maps it iterates: five holdouts whose long orbit runs ("no halt in N map steps")
are runs of this one C program with GMP integers.

`redmaps MAP K 1000000000 CK trace K` prints the state (step, flag, x, y) before each of the first K steps; Lean
iterates the map named in redmaps.c from the same start and prints the same, in redmaps.c's coordinates.  re1 is the
closed form of `ph` (lean/Phase1.lean); Lean's `ph` recurses about n/4 deep, so that map is compared only while n
stays below 10^7 (the first steps of the orbit; n triples each step).
"""
import sys, os, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

sys.set_int_max_str_digits(0)
K = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
ONLY = sys.argv[2].split(",") if len(sys.argv) > 2 else None   # e.g. re0,re1 (each map takes about 8 minutes at K = 20000)
LOOP = """#eval do
  let mut s := START
  for k in [0:KMAX] do
    IO.println (SHOW)
    match STEP with
    | none => IO.println s!"none {k}"; return
    | some s' => s := s'
"""
MAPS = {
    "mapc": ("1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA", "Map", "H35366", "((74 : Nat), (30 : Nat))",
             's!"{k} 0 {s.1} {s.2}"', "(match mapc s.1 s.2 with | .ok a c => some (a, c) | _ => none)"),
    "rb": ("1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE", "Round", "H159080", "((3 : Nat), (1 : Nat), false)",
           's!"{k} {if s.2.2 then 1 else 0} {s.1} {s.2.1}"', "next s.1 s.2.1 s.2.2"),
    "rc": ("1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD", "Macro", "H151747", "(K.p, (3 : Nat), (0 : Nat))",
           's!"{k} {if s.1 = K.p then 0 else 1} {s.2.1} {s.2.2}"', "next s"),
    "re0": ("1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE", "Map", "H107208", "((2 : Nat), (1 : Nat))",
            's!"{k} 0 {s.1} {s.2}"', "f s"),
    "re1": ("1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE", "Phase1", "H87254", "(1 : Nat)",
            's!"{k} 0 {s} 0"', "(if s < 10000000 then next s else none)"),
}


def main():
    exe = "/tmp/redmaps_dt"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(ROOT, "tools", "c", "redmaps.c"), "-l:libgmp.so.10"],
                   check=True)
    total_bad = 0
    for name, (m, mod, ns, start, show, step) in MAPS.items():
        if ONLY and name not in ONLY:
            continue
        body = f"open {ns}\n" + LOOP.replace("START", start).replace("KMAX", str(K)).replace("SHOW", show) \
            .replace("STEP", step)
        lines = lean_lines(os.path.join(ROOT, "holdouts", m, "lean"), [mod], body)
        with tempfile.TemporaryDirectory() as td:
            out = subprocess.run([exe, name, str(K), "1000000000", os.path.join(td, "ck"), "trace", str(K)],
                                 capture_output=True, text=True, cwd=td).stdout.splitlines()
        cl = [l for l in out if l[:1].isdigit()]
        lean = [l for l in lines if not l.startswith("none")]
        stops = [l for l in lines if l.startswith("none")]
        bad = 0
        for i, l in enumerate(lean):
            c = cl[i] if i < len(cl) else None
            if c != l:
                bad += 1
                print("MISMATCH", name, "Lean", l[:120], "C", None if c is None else c[:120])
                if bad > 5:
                    break
        if name != "re1" and (stops or len(lean) != len(cl)):
            bad += 1
            print("LENGTH", name, len(lean), len(cl), stops, [l for l in out if not l[:1].isdigit()][:2])
        total_bad += bad
        print(m, f"({name}):", len(lean), "map steps compared against redmaps trace;", bad, "mismatches")
    return total_bad


if __name__ == "__main__":
    main()
