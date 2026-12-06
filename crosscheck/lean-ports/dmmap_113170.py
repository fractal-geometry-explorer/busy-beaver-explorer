"""1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC: DeepMind's map `DM.next` (lean/DMMap.lean, with `deepmind_halts_iff`)
against `F` in py/map.py, the port behind "no halt in 3*10^8 iterations of the map" (`map.py far`).

The two sample the run at different moments and write the counts differently.  On the orbit and on every state
compared here they correspond as
    [k, m]     (two blocks)          <->  A(k + 1, m + 1)
    [k, m, n]  (three blocks, n odd) <->  B(k + 1, m, (n + 1) / 2)
and DM's `none` (A(a, a)) is map.py's step to a single block [2k + 3], which halts (map.py's start [1, 1, 1] is
DM's state after one step, B(2, 1, 1)).  DM's states A(a, 0) have no counterpart: map.py's step [k, k + 1] ->
[1, 2k + 3, 1] is DM's two steps A(k+1, k+2) -> A(2k+4, 0) -> B(2, 2k+3, 1), so Lean steps on from A(a, 0) and the
orbit index counts DM's other states only (the count of A(a, 0) states passed is printed).  Compared: the orbit, every state to N1 and every 1,000th to N2 (numbers
reduced mod 10^12 after FULL steps); one step from every A(a, b) and B(a, b, c) with a, b < GRID, c < 20.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 3000000
GRID = 60
FULL = 20000
sys.path.insert(0, os.path.join(D, "py"))
import importlib
fmap = importlib.import_module("map")

BODY = r"""open H113170 DM
def fmt (q : Nat) : Option State → String
  | some (.A a b) => s!"A {a % q} {b % q}"
  | some (.B a b c) => s!"B {a % q} {b % q} {c % q}"
  | none => "none"
/-- one step, and one more from an intermediate A(a, 0) -/
def next' (s : State) : Option State :=
  match next s with
  | some (.A a 0) => next (.A a 0)
  | r => r
#eval do
  let mut s : Option State := some start
  let mut k := 0
  let mut skipped := 0
  while k < N2 do
    s := s.bind next
    match s with
    | some (.A _ 0) => skipped := skipped + 1
    | _ =>
      k := k + 1
      if k ≤ N1 || k % 1000 == 0 then IO.println s!"{k} {fmt (if k ≤ FULL then 0 else 10^12) s}"
      if s.isNone then k := N2
  IO.println s!"skipped {skipped}"
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | [a, b] => IO.println (fmt 0 (next' (.A a b)))
    | [a, b, c] => IO.println (fmt 0 (next' (.B a b c)))
    | _ => IO.println "bad"
"""


def to_dm(G, q=0):
    """map.py's list as DM's state, or None where there is no counterpart"""
    m = (lambda x: x % q) if q else (lambda x: x)
    if G == 'HALT' or G is None:
        return None
    if len(G) == 1:
        return "none"
    if len(G) == 2:
        return f"A {m(G[0] + 1)} {m(G[1] + 1)}"
    if len(G) == 3 and G[2] % 2 == 1:
        return f"B {m(G[0] + 1)} {m(G[1])} {m((G[2] + 1) // 2)}"
    return None


def main():
    want = {1: "1 " + to_dm(fmap.START)}
    G = fmap.START
    for k in range(2, N2 + 1):
        G = fmap.F(G)
        if k <= N1 or k % 1000 == 0:
            want[k] = f"{k} {to_dm(G, 0 if k <= FULL else 10 ** 12)}"
        if len(G) == 1:
            break
    inputs, wantr = [], []
    for a in range(1, GRID):
        for b in range(1, GRID):
            inputs.append([a, b]); wantr.append(to_dm(fmap.F([a - 1, b - 1])))
            for c in range(1, 20):
                inputs.append([a, b - 1, c]); wantr.append(to_dm(fmap.F([a - 1, b - 1, 2 * c - 1])))
    body = BODY.replace("N1", str(N1)).replace("N2", str(N2)).replace("FULL", str(FULL))
    lines = lean_lines(os.path.join(D, "lean"), ["DMMap"], body, inputs=inputs)
    no = len([k for k in want])
    ks = [i for i, l in enumerate(lines) if l.startswith("skipped ")][0]
    orb, rest, skipped = lines[:ks], lines[ks + 1:], lines[ks].split()[1]
    bad = n = 0
    for l in orb:
        k = int(l.split()[0])
        if k in want:
            n += 1
            if want[k] != l:
                bad += 1
                if bad <= 5:
                    print("MISMATCH orbit", "Lean", l[:120], "map.py", want[k][:120])
    if n != no or len(rest) != len(wantr):
        bad += 1; print("count mismatch", n, no, len(rest), len(wantr))
    for x, a, b in zip(inputs, rest, wantr):
        if a != b:
            bad += 1
            if bad <= 10:
                print("MISMATCH state", x, "Lean", a, "map.py", b)
    print(M, ":", n, "orbit states (every one to", N1, ", every 1,000th to", N2, ") and", len(wantr),
          "single steps (", sum(w == "none" for w in wantr), "halting ) compared;", bad, "mismatches; the orbit passed", skipped, "states A(a, 0)")


if __name__ == "__main__":
    main()
