"""Check the hypothesis of lean/Chain.lean on the long P2s of the blockjump run (computed, not proved).

usage: python3 py/chain_check.py [--full] py/blockjump/results/p2full_5.4e279.txt.gz

For each long P2 the tape left of the window is read as in `py/longp2_levels.py` and turned into the region list of
Chain.lean (nearest the head first: d0 digits, M, d1 digits, X1, d2 digits, X2, d2 digits, P, next unit ...; the
window's own `1101` is the `wp` of `chainShape`, the unparsed oldest unit is the tape `L` beyond the chain).  Mirrors
`encs`, `WF` and `absorb` of Chain.lean and checks `l = wp (encs rs L)`, `WF rs`, the head protocol 0 and
`absorb rs 3 ≠ none`, i.e. `chainShape l`.  Also runs the machine and compares the tape with `encs rs' L`.

With --full the oldest unit is read too (`001 L1 0110 L0 1101` or `0010 L0 1101` at the left end: regions d0 digits,
M, d1 digits, X1, or d0 digits alone), so the chain reaches the last two or three cells of the tape, and for each long
P2 it prints the smallest number of calls at the window that would carry off the far end (the tape's left end), and
that number over the same for the chain with every digit 0 (how much of the counter's room is still free).
"""
import gzip
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from longp2_levels import parse, excursion  # noqa: E402

WORD = {('d0', 0): '1000', ('d0', 1): '1010', 'm': '0110', ('d1', 0): '0100', ('d1', 1): '0101', 'x1': '1',
        ('d2', 0): '0001', ('d2', 1): '0101', 'x2': '101', 'p': '1101'}
TY = {'d0': 0, 'm': 0, 'd1': 1, 'x1': 1, 'd2': 2, 'x2': 2, 'p': 2}
NX = {'d0': 0, 'm': 1, 'd1': 1, 'x1': 2, 'd2': 2, 'x2': 2, 'p': 0}


def sci(n, d=2):
    """n in scientific notation, also for integers too large for a float"""
    s = str(int(n))
    return '%s.%se+%02d' % (s[0], s[1:d + 1].ljust(d, '0'), len(s) - 1)


def kind(r):
    return r[0] if isinstance(r, tuple) else r


def carry(r, n):
    return (r[1] + n) // 2 if isinstance(r, tuple) else 3 * n


def upd(r, n):
    return (r[0], (r[1] + n) % 2) if isinstance(r, tuple) else r


def absorb(rs, n):
    out = []
    for r in rs:
        out.append(upd(r, n))
        n = carry(r, n)
    return out if n == 0 else None


def encs(rs, rest):
    """The tape as a string, left to right (the list is nearest the head first)."""
    return rest + ''.join(WORD[r] for r in reversed(rs))


def wf(rs):
    return all(TY[kind(b)] == NX[kind(a)] for a, b in zip(rs, rs[1:]))


def regions(units):
    rs = []
    for i, u in enumerate(units):
        if i:
            rs.append('p')
        rs += [('d0', int(b)) for b in reversed(u[0])] + ['m'] + [('d1', int(b)) for b in reversed(u[1])] + ['x1']
        rs += [('d2', int(b)) for b in reversed(u[2])] + ['x2'] + [('d2', int(b)) for b in reversed(u[3])]
    return rs


OLDEST = re.compile(r'^(.*?)((?:0100|0101)*)0110((?:1000|1010)*)1101$')
OLDEST2 = re.compile(r'^(.*?)((?:1000|1010)*)1101$')


def digits(kind_, s, one):
    return [(kind_, int(w == one)) for w in re.findall('....', s)[::-1]]


def full(units, rest):
    """Add the oldest unit at the left end to the region list."""
    rs = regions(units)
    m = OLDEST.match(rest)
    if m and m.group(1).endswith('1'):
        return rs + ['p'] + digits('d0', m.group(3), '1010') + ['m'] + digits('d1', m.group(2), '0101') + ['x1'], \
            m.group(1)[:-1]
    m = OLDEST2.match(rest)
    if m:
        return rs + ['p'] + digits('d0', m.group(2), '1010'), m.group(1)
    return rs, rest


def passes(rs, x):
    for r in rs:
        x = carry(r, x)
        if x == 0:
            return False
    return True


def threshold(rs):
    """The least number of calls into the chain that carries off its far end."""
    hi = 1
    while not passes(rs, hi):
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if passes(rs, mid):
            hi = mid
        else:
            lo = mid
    return hi


def main_full(path):
    op = gzip.open if path.endswith('.gz') else open
    worst = None
    for line in op(path, 'rt'):
        if not line.startswith('P2 '):
            continue
        m = re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)', line)
        t, a, lo, left, right = m.groups()
        if not left.endswith('101'):
            continue
        rs, rest = full(*parse(left))
        assert encs(rs, rest) + '1101' == left and wf(rs) and absorb(rs, 3) is not None
        th = threshold(rs)
        free = th / threshold([(r[0], 0) if isinstance(r, tuple) else r for r in rs])
        worst = th if worst is None else min(worst, th)
        print('%s  %d regions, left end %r; calls at the window that would reach the left end: %s; free room %.6f'
              % (sci(t), len(rs), rest, sci(th), free))
    print('least number of calls that would reach the left end at any long P2: %d (a long P2 makes 3)' % worst)


def main(path):
    op = gzip.open if path.endswith('.gz') else open
    lines = [l for l in op(path, 'rt').read().split('\n') if l.startswith('P2 ')]
    ok = bad = 0
    for line in lines:
        m = re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)', line)
        t, a, lo, left, right = m.groups()
        if not left.endswith('101'):
            continue
        units, rest = parse(left)
        rs = regions(units)
        shape = encs(rs, rest) + '1101' == left and wf(rs) and TY[kind(rs[0])] == 0
        rs2 = absorb(rs, 3)
        state, after = excursion(left, right)
        good = shape and rs2 is not None and state == 'C' and after == encs(rs2, rest) + '1101'
        ok += good
        bad += not good
        depth = next((i for i in range(len(rs)) if absorb(rs[:i + 1], 3) is not None), None)
        print('%s  chainShape %s; %d regions, the carry stops in region %s; machine agrees: %s'
              % (sci(t), 'holds' if shape and rs2 is not None else 'FAILS', len(rs), depth, good))
    print('long P2s: %d; chainShape holds and the run matches: %d; otherwise: %d' % (ok + bad, ok, bad))


if __name__ == '__main__':
    if sys.argv[1] == '--full':
        main_full(sys.argv[2])
    else:
        main(sys.argv[1])
