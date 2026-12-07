"""Cut copies of the saved exact run at 10^73459 (5-7 December 2026): what happens when a far-end block runs out.

    python3 cutcopy.py STATE.pkl LO HI KEEP SECONDS

STATE.pkl is the region-memo state of the lockstep product at 2.247·10^73459 steps saved by the countdown hunt
(`/mnt/project-files/countdown-hunt/A_state/prod2.pkl`, written by `ratrack.py run ... ckpt=`).  The run-length entry
whose count lies in (LO, HI) is shortened to about KEEP copies (by a multiple of 64, so its residues mod 4^3 are kept),
then the run goes on for SECONDS and every far-end arrival is printed with the tail of the block list.  This is a
heuristic, not the real run: it assumes that the arrivals in between only wear the blocks as the era law says.

    python3 cutcopy.py prod2.pkl 80000000 100000000 1000 300     # the block before the last (90,403,965)
    python3 cutcopy.py prod2.pkl 1200000000 1300000000 1000 150  # the last block (1,275,792,951)
"""
import os
import pickle
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratrack as R  # noqa: E402
import eralaw as E  # noqa: E402
RA = R.RA
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def sh(t):
    return ' '.join(('w%d' % x[1] if x[1] < 10 ** 12 else 'we%d' % (len(str(x[1])) - 1)) if isinstance(x, tuple)
                    else str(x) for x in t)


def go(path, lo, hi, keep, sec):
    s, _ = pickle.load(open(path, 'rb'))
    for k, v in list(s.memo.items()):      # the FAIL sentinel does not survive pickling
        if type(v) is object:
            s.memo[k] = RA.FAIL
    i = [j for j, (_, c) in enumerate(s.L) if lo < c < hi][0]
    cut = (s.L[i][1] - keep) // 64 * 64
    s.L[i][1] -= cut
    print('entry', i, 'shortened by', cut, 'to', s.L[i][1], flush=True)
    s.deadline = time.time() + sec
    sys.setrecursionlimit(1000000)
    n = 0
    try:
        while time.time() < s.deadline:
            if len(s.R) == 1 and s.d == 1:
                s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                n += 1
                print(n, RA.ndigits(s.steps), sh(E.toks(s.L[1:]))[-130:], flush=True)
                continue
            s.q = s.E(s.L, s.R, 1, s.q, s.d, None)
            s.d = 1
    except RA.Budget:
        pass
    print('arrivals', n, 'digits', RA.ndigits(s.steps), 'halted', s.halted)


if __name__ == '__main__':
    a = sys.argv[1:]
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=go, args=(a[0], int(a[1]), int(a[2]), int(a[3]), float(a[4])))
    th.start()
    th.join()
