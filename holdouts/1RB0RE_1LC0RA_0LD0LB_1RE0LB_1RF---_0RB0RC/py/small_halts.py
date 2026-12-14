"""Small tail values halt: run the exact simulator (c/segs.c) from the macro states a run of pushes produces,
a new active segment Q(y = 8; companion 0.3; h, C) with a small C, behind two ordinary frozen segments.

usage: python3 small_halts.py [CMAX] [STEPS]     (default 60, 1e9)
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from macro_check import segs_binary  # noqa: E402


def tape(tokens):
    s = '0'
    for i, (x, p) in enumerate(tokens):
        s += '1' * (x + 1) + '0' + '10' * p + ('0' if i < len(tokens) - 1 else '')
    return s


def main(argv):
    cmax = int(argv[0]) if argv else 60
    steps = argv[1] if len(argv) > 1 else '1e9'
    exe = segs_binary()
    fn = '/tmp/small_halts_%d.txt' % os.getpid()
    for C in range(6, cmax + 1, 2):
        for h in (0, 2):
            # frozen 364.14 4.3, active X.8 with companion 0.3 (X large), tail h.C 0.0 0.(C/2-3)
            open(fn, 'w').write(tape([(364, 14), (4, 3), (100002, 8), (0, 3), (h, C), (0, 0), (0, C // 2 - 3)]))
            out = subprocess.run([exe, steps], env=dict(os.environ, INITF=fn), capture_output=True, text=True).stdout
            last = out.strip().splitlines()[-1] if out.strip() else ''
            print('C=%-3d h=%d  %s' % (C, h, last if 'HALT' in last else 'no halt in %s steps' % steps))
            sys.stdout.flush()
    os.remove(fn)


if __name__ == '__main__':
    main(sys.argv[1:])
