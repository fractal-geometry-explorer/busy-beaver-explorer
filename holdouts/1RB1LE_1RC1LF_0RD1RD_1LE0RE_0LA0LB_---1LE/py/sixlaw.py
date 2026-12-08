"""Overflows with even runs of 6 or more (8 December 2026).

The list map of lean/Cycle.lean is undefined at an overflow (a left-end visit whose runs are all even) that has a run
of 6 or more.  This script checks, against the machine (listmap.tm_next), what the machine does there.

  python3 py/sixlaw.py law [N SEED]     the overflow law extended to isolated runs 6 (a timer of -1 words, ovfX below)
                                        against the machine on N random overflow lists (default 4000)
  python3 py/sixlaw.py scan L RUNS      every all-even list of at most L runs taken from RUNS (a Python list): how
                                        many come back to a left-end visit, how many halt, and the smallest number
                                        of -1 timers among the halting ones
  python3 py/sixlaw.py runout J         one cycle from a timer vector whose timer at place J from the right holds
                                        t = 0 .. 2*4^J - 1 and whose other timers are large (needs c/vcycle built
                                        as ./vcycle in this folder): the t that put a 6 into the next overflow
"""
import itertools
import os
import random
import subprocess
import sys
from collections import Counter
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from listmap import tm_next, tailF  # noqa: E402

T = tailF


def parseV(x):
    """Overflow vector of an all-even list: 2^v0 4 2^v1 4 ... 4 2^a; a run 2j+2 (j >= 2) is a 4 then j-1 entries -1."""
    V, cur = [], 0
    for r in x:
        if r == 2:
            cur += 1
        else:
            V.append(cur)
            cur = 0
            V += [-1] * ((r - 4) // 2)
    return V + [cur]


def listOfV(V):
    x = []
    for v in V[:-1]:
        if v == -1:
            x[-1] += 2
        else:
            x += [2] * v + [4]
    return x + [2] * V[-1]


def ovfX(V):
    """Next left-end visit after the overflow V (ovfL of OverflowLaw.lean when no entry is -1).

    Right to left: the last group gives 2^(a-1) 1 1 (a >= 1) or 2^v 1 2 1 (a = 0); a group v gives 2^v 1 1 T(R);
    a group v followed by one -1 entry gives 2^v 1 2 T(T(R)); the list is 1 1 T(R).  None: two -1 entries in a row,
    or a -1 entry next to an end (not modelled)."""
    vs, a = V[:-1], V[-1]
    if a >= 1:
        R = [2] * (a - 1) + [1, 1]
    else:
        if not vs:
            return [1, 2, 1]
        if vs[-1] < 0:
            return None
        R = [2] * vs[-1] + [1, 2, 1]
        vs = vs[:-1]
    pend = False
    for v in reversed(vs):
        if v == -1:
            if pend:
                return None
            pend = True
            continue
        R = ([2] * v + [1, 2] + T(T(R))) if pend else ([2] * v + [1, 1] + T(R))
        pend = False
    return None if pend else [1, 1] + T(R)


def law(n=4000, seed=1):
    rng = random.Random(seed)
    cnt = Counter()
    for _ in range(n):
        V = [rng.randint(0, 6) for _ in range(rng.randint(1, 7))]
        for i in range(1, len(V) - 1):
            if rng.random() < 0.35 and V[i - 1] >= 0:
                V[i] = -1
        if V[-1] < 0 or V[0] < 0:
            continue
        x = listOfV(V)
        assert parseV(x) == V
        exp = ovfX(V)
        if exp is None:
            cnt['not modelled'] += 1
            continue
        got = tm_next(x)
        cnt['agree' if got == exp else 'DISAGREE'] += 1
        if got != exp:
            print('DISAGREE', V, x, exp, got)
    print(dict(cnt))


def _job(x):
    z = tm_next(list(x), 10 ** 7)
    return x, (z if isinstance(z, str) else 'list')


def scan(L, runs):
    lists = [x for n in range(1, L + 1) for x in itertools.product(runs, repeat=n)]
    cnt, best = Counter(), {}
    with Pool(4) as p:
        for x, r in p.imap_unordered(_job, lists, chunksize=64):
            cnt[r] += 1
            if r == 'HALT':
                k = sum(1 for v in parseV(x) if v == -1)
                if k not in best or len(x) < len(best[k]):
                    best[k] = x
    print(len(lists), 'lists:', dict(cnt))
    for k in sorted(best)[:4]:
        print('  halting with', k, 'timers of -1, for example', best[k])


def runout(J):
    exe = os.path.join(HERE, '..', 'vcycle')
    D = 3 if J == 0 else 2 * 4 ** J
    six = []
    for t in range(D):
        R = [3001, 7000, 50000, 300000, 1000000, 3000000, 9000000]
        R = R[:J] + [t] + [10 ** 7 * (i + 1) for i in range(2)]
        out = subprocess.run([exe] + [str(v) for v in R[::-1]], capture_output=True, text=True,
                             env={'MAXC': '1'}).stdout
        if 'SIX' in out:
            six.append(t)
    print('place', J, 'decrement', D, ': a 6 at the next overflow for t =', six)


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'law'
    if cmd == 'law':
        law(int(sys.argv[2]) if len(sys.argv) > 2 else 4000, int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    elif cmd == 'scan':
        scan(int(sys.argv[2]), eval(sys.argv[3]))
    elif cmd == 'runout':
        runout(int(sys.argv[2]))
