"""1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD: the Lean round map `roundMap` / `orbit` (lean/Reduction.lean, with
`halts_iff`; a zone simulator `arun` whose answers lean/Zone.lean proves) against its Python twin py/zonemap.py and
the table py/gentab.py writes from it, which c/r3orbit.c iterates for "2^32 rounds, no halt, never stuck".

gentab.py's table has a row per tail T (in the order it finds them from the empty tail) and an entry per c in 1..3:
H, S, or (d, j) for zonemap's tail_map(T, c) = (d + 8, tail j).  The same entry is Lean's roundMap (6 + c, T): with
t = 2 copies of the block, n' = 4 (t - 2) + N = N.  Compared: every entry of the first ROWS rows, Lean against
zonemap's tail_map and the table entry against tail_map (gentab.py run in a
scratch folder, as r3orbit.c reads it); the orbit from (11, empty tail), round by round for R rounds (n in full for
FULL rounds, then mod 10^12; the tail in full).
"""
import sys, os, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD"
D = os.path.join(ROOT, "holdouts", M)
ROWS = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
R = int(sys.argv[2]) if len(sys.argv) > 2 else 40000
FULL = 2000
sys.path.insert(0, os.path.join(D, "py"))
import zonemap  # noqa: E402

BODY = r"""open H176107 TM.Zone
def bits (T : List Bool) : String := String.join (T.map fun b => if b then "1" else "0")
def fmt (q : Nat) : Res (Nat × List Bool) → String
  | .next (n, T) => s!"{if q = 0 then n else n % q} {bits T}"
  | .halt => "H"
  | .stuck => "S"
#eval do
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | c :: T => IO.println (fmt 0 (roundMap (6 + c, T.map (· == 1))))
    | _ => IO.println "bad"
  let mut o : Res (Nat × List Bool) := orbit 0
  for i in [1:RR+1] do
    o := match o with
      | .next x => roundMap x
      | r => r
    IO.println s!"o {fmt (if i ≤ FULL then 0 else 10^12) o}"
"""


def main():
    sys.set_int_max_str_digits(0)
    with tempfile.TemporaryDirectory() as td:
        subprocess.run([sys.executable, os.path.join(D, "py", "gentab.py"), str(ROWS)], cwd=td, check=True,
                       capture_output=True)
        rows = open(os.path.join(td, "tab.txt")).read().splitlines()[1:]
    tails = [r.split("#")[1].strip() for r in rows]
    inputs, want = [], []
    for r, T in zip(rows, tails):
        for c, e in enumerate(r.split("#")[0].split(), start=1):
            inputs.append([c] + [int(ch) for ch in T])
            r2 = zonemap.tail_map(tuple(int(ch) for ch in T), c)
            w = {"halt": "H", "stuck": "S"}[r2[0]] if len(r2) == 1 else f"{r2[0]} {''.join(map(str, r2[1]))}"
            # the table entry must say the same (its tail index points into gentab's list of tails)
            if e in ("H", "S"):
                tab_ok = e == w
            else:
                d, j = map(int, e.split(","))
                tab_ok = len(r2) == 2 and d + 8 == r2[0] and (j >= len(tails) or tails[j] == w.split(" ", 1)[1])
            if not tab_ok:
                print("TABLE differs from tail_map:", T, c, e, w)
                want.append("table " + e)
            else:
                want.append(w)
    body = BODY.replace("RR", str(R)).replace("FULL", str(FULL))
    lines = lean_lines(os.path.join(D, "lean"), ["Reduction"], body, inputs=inputs)
    tab, orb = lines[:len(want)], lines[len(want):]
    bad = 0
    for x, a, b in zip(inputs, tab, want):
        if a != b:
            bad += 1
            if bad <= 5:
                print("MISMATCH tail", "".join(map(str, x[1:])), "c", x[0], "Lean", a, "table", b)
    n, T = 11, ()
    for i, l in enumerate(orb, start=1):
        r = zonemap.round_map(n, T)
        if len(r) == 1:
            w = "o " + {"halt": "H", "stuck": "S"}[r[0]]
        else:
            n, T = r
            w = f"o {n if i <= FULL else n % 10 ** 12} {''.join(map(str, T))}"
        if l != w:
            bad += 1
            if bad <= 8:
                print("MISMATCH round", i, "Lean", l[:100], "zonemap", w[:100])
            break
    if len(orb) != R or len(tab) != len(want):
        bad += 1; print("count mismatch", len(tab), len(want), len(orb))
    print(M, ":", len(want), "table entries (", len(rows), "tails,", sum(w == "H" for w in want), "halting ) and", len(orb), "orbit rounds compared;", bad, "mismatches")


if __name__ == "__main__":
    main()
