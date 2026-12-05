"""1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB: Lean `event` (lean/Events.lean) against the C port c/evmap.c that
ran the event orbit past 10^316447 steps.

Lean iterates `event` from `first` (the first anchor) and prints the state after k events for every k up to 200
and at a few larger k; `evmap -n k` runs exactly k events of the C port and prints a digest (FNV over the runs
(g, b mod 2^61-1, bit length), farthest run first, left side then right).  The digest of each Lean state is
computed here the same way and compared.  The C port also does the era skip (chains of `odd` events at once), so
this checks the skip too.
"""
import sys, os, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB"
D = os.path.join(ROOT, "holdouts", M)
KS = list(range(0, 201)) + [300, 500, 1000, 2000, 3000, 5000, 8000, 12000, 20000, 50000, 100000, 200000]


def digest(l, r):
    h = 1469598103934665603
    for side in (l, r):
        for g, b in reversed(side):
            for v in (g, b % 2305843009213693951, b.bit_length()):
                h ^= v
                h = (h * 1099511628211) % (1 << 64)
        h ^= 0xabcdef
        h = (h * 1099511628211) % (1 << 64)
    return h


def main():
    body = """open H134427
#eval do
  let ks := (← readInputs INPUTS).toList.map (fun (l : List Nat) => l.headD 0)
  let mut s := first
  let mut k := 0
  for t in ks do
    while k < t do
      match event s with
      | some s' => s := s'; k := k + 1
      | none => IO.println s!"NONE {k}"; return
    IO.println s!"{k} {repr s.q} {s.l} {s.r}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Events"], body, inputs=[[k] for k in KS])
    exe = "/tmp/evmap_difftest"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(D, "c", "evmap.c"), "/lib/x86_64-linux-gnu/libgmp.so.10"],
                   check=True, stderr=subprocess.DEVNULL)
    bad = 0
    for line in lines:
        k, q, rest = line.split(" ", 2)
        k = int(k)
        l, r = rest.split("] [")
        pairs = lambda s: [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", s)]
        l, r = pairs(l), pairs(r)
        out = subprocess.run([exe, "-n", str(k)], capture_output=True, text=True).stdout
        cd = re.search(r"digest=([0-9a-f]+)", out).group(1)
        ld = "%016x" % digest(l, r)
        assert q.endswith("C"), line
        if cd != ld:
            bad += 1
            print("MISMATCH at", k, "lean", l, r, "C", out.strip().splitlines()[-1])
    print(M, ":", len(lines), "event counts compared (largest", KS[-1], "),", bad, "mismatches")


if __name__ == "__main__":
    main()
