"""Writes lean/Nine.lean: the nine tables that contain the core of lean/Core.lean.  Run from the repository root."""
import re, sys
sys.path.insert(0, 'holdouts/halving-cascade/py')
from core_search import tab
# machine: (states in the order b c a f, mirrored)
NINE = {
    '1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC': ('EFCD', 0), '1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA': ('DECB', 1),
    '1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD': ('EFDC', 0), '1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---': ('CDBA', 1),
    '1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF': ('FADE', 0), '1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF': ('BCAF', 0),
    '1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF': ('BCAF', 0), '1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE': ('ABFE', 0),
    '1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC': ('ABFE', 0)}
HEAD = open('holdouts/halving-cascade/lean/Nine.lean').read().split('/-- `1RB')[0]     # the hand-written top stays
out = HEAD
for m, (r, mir) in NINE.items():
    T = tab(m, 0)
    n = re.search(r'^namespace (H\d+)', open(f'holdouts/{m}/lean/Machine.lean').read(), re.M).group(1)
    f2 = chr(65 + T[ord(r[2]) - 65, 1][2])                                             # where `a` goes on a 1
    out += f'/-- `{m}` -/\ndef {n} : St → Bool → Option (Bool × Dir × St)\n'
    for i in range(6):
        for v in (0, 1):
            t = T[i, v]
            out += f"  | .{chr(65 + i)}, {'true' if v else 'false'} => "
            out += 'none\n' if t is None else f"some ({'true' if t[0] else 'false'}, .{t[1]}, .{chr(65 + t[2])})\n"
    e = f'(fun | .b => St.{r[0]} | .c => St.{r[1]} | .a => St.{r[2]} | .f => St.{r[3]})'
    out += f"\ntheorem {n}_core : IsCore {'(mir ' + n + ')' if mir else n} {e} St.{f2} := by core_tac\n\n"
open('holdouts/halving-cascade/lean/Nine.lean', 'w').write(out + 'end Nine\n')
