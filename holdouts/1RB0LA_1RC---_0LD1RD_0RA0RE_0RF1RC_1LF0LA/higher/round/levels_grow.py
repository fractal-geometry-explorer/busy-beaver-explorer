#!/usr/bin/env python3
"""Grow one level after another from the law of levels_check.py, in front of a gap that never runs out.

Usage: python3 levels_grow.py [top level=9]
The tape is  low part (levels 0..j-1 full, all counts odd) + level j with count c + a huge gap. One cycle of the
round model must change c to c + 1 (or, when the group is full, C_j to C_j - 1 and lay the first mark of level j + 1),
with every mark given by D(m) and every lower level turned even. The low part is then set back to all-odd (that is what
the next 2^(j+1) - 1 cycles do, checked for the lower levels in levels_check.py), so level j needs C_j cycles, not
2^(j+1) C_j. Prints C_j, the lead gap and the smallest side-condition margins met in walkers of each level."""
import sys
import model
from levels_check import D
sys.set_int_max_str_digits(0)
def stair(N): return [x for a in range(N - 1) for x in ([0, 2 * 4 ** (N - a) - 2], [1, 6])] + [list(x) for x in model.E]
def group(j, c):
    e = 2 ** (j + 5) - 3; out = []
    for m in range(2 - c % 2, c + 1, 2): out += [[0, (1 << e) + D(e, m)], [1, 6]]
    return out + (stair(2 ** (j + 4) - 3) if c % 2 else [])
def length(r): return sum(int(x[1]) for x in r)
def plain(r): return [[a, int(b)] for a, b in r]
def cyc(r, need):
    model.LOG = []; r2, steps, st = model.cycle(r); r2 = plain(r2)
    for e in model.LOG:
        if e[0] in ('over', 'odd', 'overe'): k = (e[0], st['n']); need[k] = min(need.get(k, e[-1]), e[-1])
    return r2, st
top = int(sys.argv[1]) if len(sys.argv) > 1 else 9
HUGE = lambda j: 1 << (2 ** (j + 7))
# below level 0: odd restarts 1257 8088 6468 S5, even restarts 1296 8628
low = {1: [[0, 1257], [1, 6], [0, 8088], [1, 6], [0, 6468], [1, 6]] + stair(5), 0: [[0, 1296], [1, 6], [0, 8628], [1, 6]]}
need = {}; bad = 0; C = {}; nx = {}
for j in range(top + 1):
    e = 2 ** (j + 5) - 3; N = 2 ** (j + 4) - 3; G = HUGE(j)
    delta = length(low[1]) - length(low[0]) - 24 * (2 ** (j + 1) - 1)     # what the lead gap loses until the lower levels
    # are all odd again: 2^(j+1) - 1 cycles, and every cycle makes the right side 24 cells longer
    r2, st = cyc(low[1] + [[0, G]] + [[1, 6]], need)      # first visit: lead gap, first mark or staircase
    if r2[:len(low[0])] != low[0]: print('level', j, 'first visit: lower levels are not all even'); bad += 1; break
    rest = r2[len(low[0]):]; lead = rest[0][1]; c = 0
    # the first visit lays the staircase only (count "-1"): the lead gap, then the staircase, then what is left of the gap
    if rest[1] != [1, 6] or rest[2:2 + len(stair(N))] != stair(N) or st['n'] != N: print('level', j, 'first visit: unexpected', st['n'], N); bad += 1; break
    tail = rest[2 + len(stair(N)):]; body = [[0, lead - delta], [1, 6]] + stair(N) + tail
    print('level', j, 'first visit: lead gap 2^%d*%.6f' % (lead.bit_length() - 1, (lead >> max(0, lead.bit_length() - 50)) / 2.0 ** min(49, lead.bit_length() - 1)), 'delta bits', delta.bit_length(), flush=True)
    c = -1; leads = {}
    while True:
        r2, st = cyc(low[1] + body, need)
        if r2[:len(low[0])] != low[0]: print('level', j, 'after count', c, ': lower levels are not all even'); bad += 1; break
        rest = r2[len(low[0]):]; near = rest[2:]; up = group(j, c + 1); down = group(j, c - 1) if c > 0 else None
        fits = lambda g: rest[1] == [1, 6] and near[:len(g)] == g
        if c % 2 == 0:                                # even: the walker dies here and lays a mark and a staircase
            if not fits(up) or st['n'] != N: print('level', j, 'count', c, '-> up differs, walker level', st['n']); bad += 1; break
            c += 1
        else:                                         # odd: the walker passes on; the staircase goes
            nx.setdefault(j, {}).setdefault(st['n'], []).append(c)
            if fits(up): c += 1
            elif down is not None and fits(down): C[j] = c; break
            else: print('level', j, 'count', c, 'passes, marks differ'); bad += 1; break
        g = group(j, c); leads.setdefault(c % 2, set()).add(rest[0][1])
        # the gap behind the group is made endless again
        body = [[0, rest[0][1] - delta], [1, 6]] + g + [[0, G], [1, 6]]
    if len(leads.get(0, ())) != 1 or len(leads.get(1, ())) != 1 or min(leads[0]) - min(leads[1]) != (3 * e + 39) // 2:
        print('level', j, 'lead gaps differ'); bad += 1
    if bad: break
    cc = C[j]
    if cc % 2 == 0: print('level', j, 'full at an even count', cc); bad += 1; break
    ev = group(j, cc - 1); od = group(j, cc)
    leven = rest[0][1]
    if rest[1] != [1, 6] or rest[2:2 + len(ev)] != ev: print('level', j, 'full: C -> C-1 differs'); bad += 1; break
    lodd = body[0][1]
    low = {1: low[1] + [[0, lodd], [1, 6]] + od, 0: low[0] + [[0, leven], [1, 6]] + ev}
    print('  full size C =', cc, ' (e - log2(0.9(e+17)))/2 = %.4f' % ((e - __import__('math').log2(.9 * (e + 17))) / 2), ' level of the walker that passes on', {n: '%d..%d' % (min(x), max(x)) for n, x in nx[j].items()}, 'margins', {k: (v if v < 10**9 else '2^%d' % v.bit_length()) for k, v in sorted(need.items()) if k[1] == N}, flush=True)
print('ALL LEVELS FOLLOW THE LAW' if not bad else 'STOPPED')
