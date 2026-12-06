"""1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---: the Lean visit rule `ordinary` (lean/Macro.lean, `ordinary_visit`)
against `step` in py/counters.py, the rule behind `longrun.py` (no halt in 10^8 visits) and `accel.py` (its
odometer in closed form, 10^1757 visits).

`ordinary` is proved for the visits that are not rebuilds (it is `none` exactly there, by its definition); the
rebuilds of counters.py have no Lean map. Compared: at every visit of the run from the first visit up to N, Lean's
`ordinary` is `none` exactly when counters.py says the visit is not ordinary, and otherwise gives the same counter
list (after counters.py's normal form); the same on NR random lists (counters 0..6, last 1..9, separators 0/1)
where counters.py covers the shape. Step counts are not compared (Lean's rule states reachability, not a count).
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---"
D = os.path.join(ROOT, "holdouts", M)
sys.path.insert(0, os.path.join(D, "py"))
import counters
from macro import to_pairs

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 300000
NR = int(float(sys.argv[2])) if len(sys.argv) > 2 else 100000
CHUNK = 20000

BODY = r"""open H16609
def dec : List Nat → List (Bool × Nat)
  | s :: c :: r => (s == 1, c) :: dec r
  | _ => []
#eval do
  let xs ← readInputs INPUTS
  for l in xs do
    match l with
    | k :: r =>
      match ordinary k (dec r) with
      | some (k', ps) =>
        IO.println s!"V {k'} {" ".intercalate (ps.map fun (p : Bool × Nat) => let (s, c) := p; s!"{s.toNat} {c}")}"
      | none => IO.println "V none"
    | [] => IO.println "V bad"
"""


def enc(cs, ss):
    k, ps = to_pairs(cs, ss)
    return [k] + [x for s, c in ps for x in (int(s), c)]


def from_lean(line):
    w = line.split()[1:]
    k, rest = int(w[0]), list(map(int, w[1:]))
    ps = [(rest[i] == 1, rest[i + 1]) for i in range(0, len(rest), 2)]
    cs = [c for _, c in reversed(ps)] + [k]
    ss = ['1' if s else '0' for s, _ in reversed(ps)]
    return counters.norm(cs, ss)


def main():
    rnd = random.Random(16609)
    inputs, want = [], []
    cs, ss = [2, 2], ['0']
    for _ in range(N):
        inputs.append(enc(cs, ss))
        cs, ss, _, kind = counters.step(cs, ss)
        want.append((kind, (cs, ss)))
    skipped = 0
    for _ in range(NR):
        m = rnd.randint(1, 7)
        c0 = [rnd.randint(0, 6) for _ in range(m - 1)] + [rnd.randint(1, 9)]
        s0 = [rnd.choice('01') for _ in range(m - 1)]
        try:
            c2, s2, _, kind = counters.step(c0, s0)
        except counters.Unknown:
            skipped += 1
            continue
        inputs.append(enc(c0, s0)); want.append((kind, (c2, s2)))
    lines = []
    for i in range(0, len(inputs), CHUNK):     # one #eval over many inputs slows down more than linearly
        lines += lean_lines(os.path.join(D, "lean"), ["Macro"], BODY, inputs=inputs[i:i + CHUNK])
    bad = 0 if len(lines) == len(want) else 1
    if bad:
        print("line counts differ: Lean", len(lines), "counters.py", len(want))
    ordn = 0
    for i, (l, (kind, w)) in enumerate(zip(lines, want)):
        if kind != "ordinary":
            ok = l == "V none"
        else:
            ordn += 1
            ok = l != "V none" and from_lean(l) == (list(w[0]), list(w[1]))
        if not ok:
            bad += 1
            if bad <= 5:
                print("MISMATCH input", i, inputs[i][:20], "Lean", l[:120], "counters.py", kind, str(w)[:120])
    print(M, ":", N, "visits of the run and", NR - skipped, "random lists (", ordn, "ordinary visits in all, the",
          len(want) - ordn, "others none in Lean;", skipped, "random shapes outside counters.py skipped ) compared;",
          bad, "mismatches")


if __name__ == "__main__":
    main()
