"""Check the hypothesis of lean/Chain.lean on the long P2s of the blockjump run (computed, not proved).

usage: python3 py/chain_check.py py/blockjump/results/p2full_5.4e279.txt.gz

For each long P2 the tape left of the window is read as in `py/longp2_levels.py` and turned into the region list of
Chain.lean (nearest the head first: d0 digits, M, d1 digits, X1, d2 digits, X2, d2 digits, P, next unit ...; the
window's own `1101` is the `wp` of `chainShape`, the unparsed oldest unit is the tape `L` beyond the chain).  Mirrors
`encs`, `WF` and `absorb` of Chain.lean and checks `l = wp (encs rs L)`, `WF rs`, the head protocol 0 and
`absorb rs 3 ≠ none`, i.e. `chainShape l`.  Also runs the machine and compares the tape with `encs rs' L`.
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
        print('%.2e  chainShape %s; %d regions, the carry stops in region %s; machine agrees: %s'
              % (int(t), 'holds' if shape and rs2 is not None else 'FAILS', len(rs), depth, good))
    print('long P2s: %d; chainShape holds and the run matches: %d; otherwise: %d' % (ok + bad, ok, bad))


if __name__ == '__main__':
    main(sys.argv[1])
