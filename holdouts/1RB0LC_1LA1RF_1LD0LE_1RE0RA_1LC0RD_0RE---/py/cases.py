"""Which fuel/gap cases of a transfer start have a Lean theorem, over a grid of generic starts.

A start `M[c, ..] 0 n0 M[f, h, ..]` is matched by `cover.cover` (the same predicates as the coverage scan of the
run) with the tape below the left block's top gap one of a few generic shapes. Prints every combination of
(parity of c, f - c, right block length, h, n0) that no theorem takes, per shape.

usage: python3 py/cases.py          (seconds)
"""
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover as C

W0 = [0, 1, 1, 0, 0]
SHAPES = {'mover below': W0 + [('P', 9)] + W0 + [('P', 12)],
          'frozen 1, run, mover': [1, ('P', 7)] + W0 + [('P', 9)],
          'frozen 0, run, mover': [0, ('P', 7)] + W0 + [('P', 9)],
          'left end': [1, 'END']}

def main():
    for name, L in SHAPES.items():
        miss = collections.defaultdict(list)
        for cp in (0, 1):
            c = 20 + cp
            for d in list(range(-21, -18)) + [-10] + list(range(-3, 6)):
                f = c + d
                if f < 0: continue
                for rl, gs in ((1, [f]), (2, [f, 9]), (3, [f, 9, 8]), (3, [f, 1, 8])):
                    for n0 in (2, 3, 4):
                        if not C.cover(c, n0, gs, L):
                            key = ('c odd' if cp else 'c even', 'f=c%+d' % d if d > -19 else 'f=%d' % f,
                                   'rl=%d' % rl, 'h=%s' % (gs[1] if rl > 1 else '-'))
                            miss[key].append(n0)
        print('==', name, '(%d open)' % len(miss))
        for k in sorted(miss): print('  ', *k, 'n0 =', miss[k])

if __name__ == '__main__':
    main()
