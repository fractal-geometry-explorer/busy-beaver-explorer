"""1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC: the Lean round map `next` / `orbit` (lean/Round.lean, with `halts_iff`)
against `orbit` in py/orbit.py, the port behind "1,000,000 rounds of the orbit" (no halting pair).

orbit.py's `orbit(N)` returns the state after N rounds from (8, 1); it is called for every N <= N1 and for the
checkpoints CK, and compared with Lean's `orbit N` (m in full to N1, then m mod 10^12 and its bit length, and k).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
CK = [int(float(x)) for x in (sys.argv[2] if len(sys.argv) > 2 else "1e4,3e4,1e5,3e5").split(",")]
sys.path.insert(0, os.path.join(D, "py"))
import orbit  # noqa: E402

BODY = r"""open H91443
#eval do
  let mut o : Option (Nat × Nat) := orbit 0
  let ck : List Nat := CKS
  for n in [1:NMAX+1] do
    o := match o with
      | some (m, k) => next m k
      | none => none
    if n ≤ N1 || ck.contains n then
      match o with
      | some (m, k) =>
        if n ≤ N1 then IO.println s!"{n} {m} {k}"
        else IO.println s!"{n} {m % 10^12} {Nat.log2 m + 1} {k}"
      | none => IO.println s!"{n} halt"
"""


def main():
    want = []
    for n in list(range(1, N1 + 1)) + CK:
        st, _, m, k, _ = orbit.orbit(n)
        if st == "halt":
            want.append(f"{n} halt"); break
        want.append(f"{n} {m} {k}" if n <= N1 else f"{n} {m % 10 ** 12} {m.bit_length()} {k}")
    body = BODY.replace("CKS", str(CK)).replace("NMAX", str(max(CK + [N1]))).replace("N1", str(N1))
    lines = lean_lines(os.path.join(D, "lean"), ["Round"], body)
    bad = 0
    if len(lines) != len(want):
        bad += 1; print("count mismatch", len(lines), len(want))
    for a, b in zip(lines, want):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH Lean", a[:100], "orbit.py", b[:100])
    print(M, ":", len(want), "orbit states (every round to", N1, "and rounds", CK, ") compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
