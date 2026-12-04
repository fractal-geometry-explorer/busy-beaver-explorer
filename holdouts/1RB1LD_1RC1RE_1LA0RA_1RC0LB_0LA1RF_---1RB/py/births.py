"""Log every run-out of the last timer T_1 along the deep period-skip run (pskip.py with residues, res.py).

At each arrival the tail timers T_1, T_2, ... (words 111110, from the right end) are read off the run-length tape.
When T_1 is larger than at the previous arrival, a new T_1 was born: the line gives the arrival count, the size of
the new T_1 (exact below 10^9, else 2^bits, R2^bits when held by residues), its residues mod 4 and mod 64, and the
previous T_1, T_2.  haltscreen.py shows that a run-out halts exactly when the new T_1 is born with 4 words, so a
newborn T_1 far above 4 means that run-out could not halt.

usage: python3 births.py MACHINE SECONDS OUTFILE [mirror]
Trust: heuristic, as pskip.py (exact between jumps; jumps extrapolate the period law).
"""
import os
import sys
import threading

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
import pskip as PS  # noqa: E402
import ratrack as RT  # noqa: E402
from res import Res, Undecided  # noqa: E402
RA = PS.RA


def _zero(x):
    return not isinstance(x, Res) and x == 0


def tail(L):
    d, acc = [], 0
    for r in RT.runs_of(L[1:], 6):
        if isinstance(r, tuple):
            acc = acc + r[1]
        elif r == 5:
            acc = acc + 1
        else:
            if not _zero(acc):
                d.append(('w', acc))
                acc = 0
            d.append(r)
    if not _zero(acc):
        d.append(('w', acc))
    if len(d) < 3 or d[-2] != 8:
        return None
    toks, tim, j = d[:-2], [], len(d) - 3
    while j >= 1 and isinstance(toks[j], tuple) and toks[j - 1] == 7:
        tim.append(toks[j][1])
        j -= 2
    return tim


def sz(x):
    try:
        if isinstance(x, Res):
            return 'R2^%d' % x.lg
        return str(x) if x < 10 ** 9 else '2^%d' % x.bit_length()
    except Undecided:
        return '?'


def md(x, m):
    try:
        return int(x % m)
    except Undecided:
        return '?'


def main():
    m, sec, out = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    if 'mirror' in sys.argv[4:]:
        m = RA.mirror(m)
    f = open(out, 'w')
    st = {'prev': None, 'n': 0}

    def cb(r):
        if r.s.q != 0:
            return
        t = tail(r.s.L)
        if not t or len(t) < 2:
            return
        pv = st['prev']
        if pv is not None:
            try:
                born = t[0] > pv[0]
            except Undecided:
                born = True
            if born:
                st['n'] += 1
                f.write('arrival %s: new T_1 = %s (mod 4: %s, mod 64: %s); before: T_1 = %s, T_2 = %s\n' % (
                    sz(r.arr), sz(t[0]), md(t[0], 4), md(t[0], 64), sz(pv[0]), sz(pv[1])))
                f.flush()
        st['prev'] = t
    r = PS.Runner(m, 6, 20000, 4, 60, False)
    r.resmode = True
    r.maxK = 2 ** 10000000
    r.run(sec, None, cb=cb)
    f.write('END births %d; %s\n' % (st['n'], PS.summary(r)[:200]))
    f.close()


if __name__ == '__main__':
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=main)
    th.start()
    th.join()
