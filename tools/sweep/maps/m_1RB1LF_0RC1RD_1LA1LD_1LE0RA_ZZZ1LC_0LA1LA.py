"""1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA: lean/Map.lean `mapc`, `orbit`, `halts_iff` (orbit_dom: never .small).

K2 a c = A>0 1^a 0 1^c.  mapc a c (Lean, case for case; natural subtraction never truncates in the branches taken):
  a odd, a < 4 or c < 6: .small (outside the reachable round starts; Stuck here)
  c even: c <= a + 8: (a + 12 - c, 3c - 6);  c <= a + 12: halt;  else (c - a - 10, 3a + 27)
  c odd:  c + 5 <= a: (a - c - 1, 3c + 6);   c < a: halt;       else (c - a + 3, 3a)
Halts from blank iff the orbit of (74, 30) reaches halt.  Before this module the map ran as `mapc` in
tools/c/redmaps.c (checked against Lean by crosscheck/lean-ports/redmaps_lean.py)."""
from maps._common import Stuck, bl

MACHINE = "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA"
LEAN = "holdouts/1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA/lean/Map.lean: mapc, orbit, halts_iff"
VARS = ("a", "c")
START = (74, 30)
HALT = "c even with c - a in {10, 12}, or c odd with a - c in {1, 3}"
KIND = "subtractive-3x"
BOUND = "2e7 rounds, tools/c/redmaps.c mapc (status.json)"


def step(s):
    a, c = s
    if a % 2 == 1 or a < 4 or c < 6:
        raise Stuck("mapc = .small (a odd, a < 4 or c < 6), outside orbit_dom")
    if c % 2 == 0:
        if c <= a + 8:
            return (a + 12 - c, 3 * c - 6), "e<"
        if c <= a + 12:
            return None, "H"
        return (c - a - 10, 3 * a + 27), "e>"
    if c + 5 <= a:
        return (a - c - 1, 3 * c + 6), "o<"
    if c < a:
        return None, "H"
    return (c - a + 3, 3 * a), "o>"


def margin(s):
    """Distance of the deciding difference to the nearest halting value (c - a = 11 for c even, a - c = 2 odd)."""
    a, c = s
    return bl(c - a - 11) if c % 2 == 0 else bl(a - c - 2)
