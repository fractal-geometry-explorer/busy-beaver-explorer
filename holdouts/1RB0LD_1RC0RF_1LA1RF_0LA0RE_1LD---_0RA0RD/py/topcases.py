"""Which far-end configurations of the draining ternary odometer halt (2 December 2026).

Start tapes: a top wall, optionally a middle gadget directly below it, a first digit with a small run, and three
digits with large runs (1000, 3000, 9000 blocks, all Z) and a last run of 500.  Each is followed with the exact
sweeps of py/cdigits.py until it halts or SWEEPS sweeps pass.  The lower runs are far too large to run out, so
the outcome is decided by the far end alone.

    python3 py/topcases.py [SWEEPS] > data/topcases.txt
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cdigits as C  # noqa: E402

S = C.SPEC
W = {'Z': '101010', 'O': '10', 'T': '100000'}


def cells(digits, last):
    s = ''
    for w, r in digits:
        s += '1000' * r
        if w in W:
            s += W[w]
        else:
            a, b = w[1:].split('_')
            s += '1' * int(a) + '0' * int(b)
    return s + '1000' * last + '100'


def follow(digits, last, sweeps):
    st = C.parse('B' + cells(digits, last))
    if st is None:
        return 'unparsed', 0, []
    tops = []
    for i in range(sweeps):
        t = st[1][0][0]
        if not tops or tops[-1] != t:
            tops.append(t)
        r = S.sweep(st, carry=C.CARRY)
        if r[0] != 'ok':
            return r[0], i, tops
        st = r[1]
    return 'runs on', sweeps, tops


def main():
    sweeps = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    lower = [('Z', 1000), ('Z', 3000), ('Z', 9000)]
    gadgets = [('none', lambda a: [])] + [
        ('[a]b2_3', lambda a: [('b2_3', a)]),
        ('[a]O [0]b2_1', lambda a: [('O', a), ('b2_1', 0)]),
        ('[a]O [0]b1_2', lambda a: [('O', a), ('b1_2', 0)])]
    n = h = 0
    for top in ('b1_2', 'b2_1', 'b1_4', 'b2_3', 'b3_1', 'b2_2', 'b2_5', 'b3_3'):
        for gname, g in gadgets:
            for a in ((0,) if gname == 'none' else range(0, 4)):
                for w, r in itertools.product('ZOT', range(0, 5)):
                    d = [(top, 0)] + g(a) + [(w, r)] + lower
                    res, i, tops = follow(d, 500, sweeps)
                    n += 1
                    h += res == 'halt'
                    print('%-5s | %-13s a=%d | [%d]%s | %-8s after %4d sweeps | top walls: %s' % (
                        top, gname, a, r, w, res, i, ' '.join(tops[:12])))
    print('# %d start tapes, %d halt' % (n, h))


if __name__ == '__main__':
    main()
