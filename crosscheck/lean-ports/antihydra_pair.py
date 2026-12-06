"""Antihydra 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA and its variant 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA:
the Lean walks (`nxt`/`orbit` in lean/Macro.lean, ns H9785; `next`/`orbit` in lean/Macro.lean and
lean/Reduction.lean, ns H174634, both with `halts_iff`) against the Python iterations behind "the walk does not stop
in 10^6 steps" (`py/walk.py run`, `nxt`) and "10^5 rounds, the counter never below 1" (`py/orbit.py`; its loop is
inline in `main`, so the script uses a line-for-line copy of it).

Their deepest bounds (10^203416 and 10^179118 steps) come from the region-memo engine (regaccel.py), not from these
maps, so they are not tested here. Compared: every point of each orbit up to N (exact while the numbers have at most
FULL steps behind them, then mod 10^12 with the parity and the counter exact), and `orbit 2000` evaluated directly.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

A = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
V = "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA"
sys.path.insert(0, os.path.join(ROOT, "holdouts", A, "py"))
import walk
sys.set_int_max_str_digits(0)

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 100000
FULL = 3000
MOD = 10 ** 12

BODY_A = r"""open H9785
def fmt (i : Nat) : Option (Nat × Nat) → String
  | some (p, a) => if i ≤ FULL then s!"{p} {a}" else s!"{p} {a % MOD} {a % 2}"
  | none => "none"
#eval do
  let mut o : Option (Nat × Nat) := some (2, 7)
  for i in [1:N+1] do
    o := o.bind nxt
    IO.println s!"W {i} {fmt i o}"
#eval IO.println s!"D {fmt 2000 (orbit 2000)}"
"""

BODY_V = r"""open H174634
def fmt (i : Nat) : Option S2 → String
  | some (.r n m) => if i ≤ FULL then s!"r {n} {m}" else s!"r {n % MOD} {n % 2} {m}"
  | some (.z k) => if i ≤ FULL then s!"z {k}" else s!"z {k % MOD} {k % 2}"
  | none => "none"
#eval do
  let mut o : Option S2 := some (.z 1)
  for i in [1:N+1] do
    o := o.bind next
    IO.println s!"W {i} {fmt i o}"
#eval IO.println s!"D {fmt 2000 (orbit 2000)}"
"""


def sub(b):
    return b.replace("FULL", str(FULL)).replace("MOD", str(MOD)).replace("N+1", str(N + 1))


def walk_want():
    out, o = [], (2, 7)
    for i in range(1, N + 1):
        o = None if o is None else walk.nxt(*o)
        if o is None:
            s = "none"
        else:
            p, a = o
            s = f"{p} {a}" if i <= FULL else f"{p} {a % MOD} {a % 2}"
        out.append(f"W {i} {s}")
        if i == 2000:
            d = f"D {s}"
    return out + [d]


def variant_want():
    # py/orbit.py main(), the loop copied: (n, m) with Z k = (k - 1, -1)
    out, n, m, dead = [], 0, -1, False
    for i in range(1, N + 1):
        if not dead:
            if n % 2 == 0:
                n, m = 3 * n // 2 + 2, m + 2
            else:
                if m == -1:
                    dead = True
                else:
                    n, m = (3 * n + 7) // 2, m - 1
        if dead:
            s = "none"
        elif m == -1:
            s = f"z {n + 1}" if i <= FULL else f"z {(n + 1) % MOD} {(n + 1) % 2}"
        else:
            s = f"r {n} {m}" if i <= FULL else f"r {n % MOD} {n % 2} {m}"
        out.append(f"W {i} {s}")
        if i == 2000:
            d = f"D {s}"
    return out + [d]


def compare(M, lines, want):
    bad = 0 if len(lines) == len(want) else 1
    if bad:
        print("line counts differ", len(lines), len(want))
    for l, w in zip(lines, want):
        if l.split() != w.split():
            bad += 1
            if bad <= 5:
                print("MISMATCH", M, "Lean", l[:120], "Python", w[:120])
    print(M, ":", N, "walk steps and orbit 2000 compared;", bad, "mismatches")


def main():
    compare(A, lean_lines(os.path.join(ROOT, "holdouts", A, "lean"), ["Macro"], sub(BODY_A)), walk_want())
    compare(V, lean_lines(os.path.join(ROOT, "holdouts", V, "lean"), ["Reduction"], sub(BODY_V)), variant_want())


if __name__ == "__main__":
    main()
