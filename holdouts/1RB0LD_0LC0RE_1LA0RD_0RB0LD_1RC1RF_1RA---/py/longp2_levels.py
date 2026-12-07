"""The level chain left of a long P2, and the "+3 per wrap" law (computed, not proved).

usage: python3 py/longp2_levels.py py/blockjump/results/p2full_5.4e279.txt.gz

Input: the P2 lines of the longrun job 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA----longp2-fullctx (`P2 t=.. a=..
ctx=<whole tape left of a>|<8 cells>`).  For each long P2 (left tape ending 1 0 1, nearest last):

1. Parse the tape left of the window, right to left, into units
       L3 (0001 = 0, 0101 = 1)  1010  L2 (0010 = 0, 1010 = 1)  L1 (0100 = 0, 0101 = 1)  0110  L0 (1000 = 0, 1010 = 1)  1101
   (most significant digit first; the last cell of the 1010 L2 block is 1, so L2's lowest digit reads 0011/1011, or
   the block is 1011 when L2 is empty).  The oldest unit, at the left end, is `1 L1 0110 L0 1101` or `0010 L0 1101`;
   it is left unparsed.
2. Predict: L0 of the rightmost unit gets 3; a level with k digits and value v that gets x keeps (v + x) mod 2^k and
   passes 3 * floor((v + x) / 2^k) to the next level to the left (an empty level passes 3 * x); L3 of one unit passes
   to L0 of the unit on its left.
3. Run the machine from the P2 until the head comes back to the window, and compare the tape with the prediction.

Prints one line per long P2 (levels reached, levels in the chain, the level that absorbs the carry) and a summary.
"""
import gzip
import re
import sys

T = {('A', 0): (1, 1, 'B'), ('A', 1): (0, -1, 'D'), ('B', 0): (0, -1, 'C'), ('B', 1): (0, 1, 'E'),
     ('C', 0): (1, -1, 'A'), ('C', 1): (0, 1, 'D'), ('D', 0): (0, 1, 'B'), ('D', 1): (0, -1, 'D'),
     ('E', 0): (1, 1, 'C'), ('E', 1): (1, 1, 'F'), ('F', 0): (1, 1, 'A'), ('F', 1): None}
W = {0: ('1000', '1010'), 1: ('0100', '0101'), 2: ('0010', '1010'), 3: ('0001', '0101')}
D3, D2, D1, D0 = '(?:0001|0101)', '(?:0010|1010)', '(?:0100|0101)', '(?:1000|1010)'
UNIT = re.compile(r'(%s*)(?:1010(%s*(?:0011|1011))|1011())(%s*)0110(%s*)1101$' % (D3, D2, D1, D0))


def excursion(left, right):
    """C at cell a (0) reading 0, `left` the cells left of a; run until the head is back on a."""
    n = len(left)
    tape = {i - n: int(c) for i, c in enumerate(left)}
    tape[0] = 0
    for i, c in enumerate(right[1:]):
        tape[i + 1] = int(c)
    p, s, t = 0, 'C', 0
    while t == 0 or p != 0:
        tr = T[(s, tape.get(p, 0))]
        if tr is None:
            return 'HALT', None
        tape[p] = tr[0]
        p += tr[1]
        s = tr[2]
        t += 1
    return s, ''.join(str(tape.get(q, 0)) for q in range(-n, 0))


def bits(s, zero):
    return ''.join('0' if s[j:j + 4] == zero else '1' for j in range(0, len(s), 4))


def parse(left):
    """Units right to left, each [L0, L1, L2, L3] as bit strings; and the unparsed rest at the left end."""
    w, units = left, []
    while w:
        m = UNIT.search(w)
        if not m or m.start() == len(w):
            break
        l2 = m.group(2) or ''
        l2 = l2[:-1] + '0' if l2 else ''
        units.append([bits(m.group(5), W[0][0]), bits(m.group(4), W[1][0]), bits(l2, W[2][0]), bits(m.group(1), W[3][0])])
        w = w[:m.start()]
    return units, w


def encode(units, rest):
    s = rest
    for u in reversed(units):
        l2 = '1010' + ''.join(W[2][int(x)] for x in u[2])
        s += ''.join(W[3][int(x)] for x in u[3]) + l2[:-1] + '1' + ''.join(W[1][int(x)] for x in u[1]) + '0110' \
            + ''.join(W[0][int(x)] for x in u[0]) + '1101'
    return s


def add3(units):
    """The prediction: (new units, number of levels reached, (digits, value) of the absorbing level) or None if the
    carry runs past every parsed level."""
    units = [list(u) for u in units]
    x, depth = 3, 0
    for u in units:
        for i in range(4):
            b = u[i]
            k, v = len(b), (int(b, 2) if b else 0)
            depth += 1
            if k == 0:
                x = 3 * x
                continue
            u[i] = bin((v + x) % 2 ** k)[2:].zfill(k)
            w = (v + x) >> k
            if w == 0:
                return units, depth, (k, v)
            x = 3 * w
    return None


def main(path):
    op = gzip.open if path.endswith('.gz') else open
    lines = [l for l in op(path, 'rt').read().split('\n') if l.startswith('P2 ')]
    ok = bad = 0
    for line in lines:
        m = re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)', line)
        t, a, lo, left, right = m.groups()
        if not left.endswith('101'):
            continue                          # short P2
        units, rest = parse(left)
        state, after = excursion(left, right)
        pred = add3(units)
        nlev = 4 * len(units)
        if pred is None:
            print('%.2e  returns in %s; carry passes all %d parsed levels' % (int(t), state, nlev))
            bad += 1
            continue
        nu, depth, (k, v) = pred
        same = encode(nu, rest) == after
        ok += same and state == 'C'
        bad += not (same and state == 'C')
        print('%.2e  returns in %s; law %s; carry reaches level %d of %d (absorbed by a %d-digit level holding %d)'
              % (int(t), state, 'holds' if same else 'FAILS', depth, nlev, k, v))
    print('long P2s: %d; law holds and the head returns in C: %d; otherwise: %d' % (ok + bad, ok, bad))


if __name__ == '__main__':
    main(sys.argv[1])
