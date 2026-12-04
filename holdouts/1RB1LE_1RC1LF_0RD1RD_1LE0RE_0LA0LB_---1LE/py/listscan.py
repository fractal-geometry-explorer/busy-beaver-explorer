"""One overflow cycle from every block list in a family (4 December 2026).

A right-end visit in D form is the head in state D on the last cell of 1^b0 0 1^b1 0 ... 0 1^b(m-1); the blocks
are 1 mod 3, b = 3w + 1, and w is a timer in words of `110` (the timer at index i from the right loses
D(i) = 3 (i = 0) or 2*4^i (i >= 1) words per cycle).  `c/rmap2` runs the machine from such a tape until one of:
  list     the next D-form visit of the right end (the cycle's output, a list again),
  BOUNCER  the tape becomes 0 (110)^(n+1) 1 with E on the blank cell at the left end (never halts:
           lean/Bouncer.lean, bounce_never_halts),
  HALT     a halt,
  MAX      none of these within the step budget.
From the second right-end visit on (blocks 28 421 in D form, near step 95,287; the first visit, 423 2, has a
last block that is not 1 mod 3), the run from blank tape is a sequence of such cycles, so the machine halts iff
some cycle from a reachable list halts.

usage (in this folder, after `gcc -O2 -o c/rmap2 c/rmap2.c`):
  python3 py/listscan.py exhaustive M HI          every list of M blocks with words 0..HI-1
  python3 py/listscan.py random MAXM N SEED       N random lists of 1..MAXM blocks, words near 0, D(i), 2 D(i)
  python3 py/listscan.py level I                  one run-out at index I: every remainder 0..D(I)+7, the other
                                                  timers large, four residue patterns of the neighbours
  python3 py/listscan.py top                      the top-timer run-out (item 7 of the 4 December plan): T1 in
                                                  {0, 1, 2} against T2 0..47, T3 and T4 small, at threshold or large
                                                  (6,480 lists)
  python3 py/listscan.py verify                   the real run: the README's right-end table, cycle by cycle
Prints one summary line {outcome: count}; every HALT, MAX or non-list output is printed in full.
"""
import itertools
import os
import random
import subprocess
import sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
RMAP = os.path.join(HERE, '..', 'c', 'rmap2')


def D(i):
    return 3 if i == 0 else 2 * 4 ** i


def cycle(words, maxsteps=10 ** 11):
    out = subprocess.run([RMAP] + [str(3 * w + 1) for w in words], capture_output=True, text=True,
                         env={'MAXSTEPS': str(maxsteps)}).stdout
    if ':' not in out:
        return out.split()[0], None
    blocks = [int(t) if not t.startswith('0^') else -1 for t in out.split(':')[1].split()]
    if any(b < 0 or b % 3 != 1 for b in blocks):
        return 'ODD', blocks
    return 'list', [(b - 1) // 3 for b in blocks]


def job(ws):
    k, res = cycle(list(ws))
    return tuple(ws), k, res


def scan(lists, show=False):
    cnt = {}
    with Pool(4) as p:
        for ws, k, res in p.imap(job, lists, chunksize=16):
            cnt[k] = cnt.get(k, 0) + 1
            if k not in ('list', 'BOUNCER') or show:
                print(k, list(ws), res, flush=True)
    print('summary', len(lists), 'lists:', cnt, flush=True)
    return cnt


def rand_lists(maxm, n, seed):
    out = []
    for s in range(seed, seed + n):
        rng = random.Random(s)
        m = rng.randint(1, maxm)
        ws = []
        for j in range(m):
            i, r = m - 1 - j, rng.random()
            d = D(i)
            ws.append(rng.randint(0, 12) if r < .35 else max(0, d + rng.randint(-12, 12)) if r < .6 else
                      rng.randint(0, 2 * d + 5) if r < .8 else max(0, 2 * d + rng.randint(-12, 12)))
        out.append(ws)
    return out


def level_lists(i):
    m, out = i + 2, []
    for v in range(D(i) + 8):
        for rl, rr in ((0, 0), (1, 1), (2, 3), (3, 2)):
            ws = []
            for j in range(m):
                idx = m - 1 - j
                r = rl if idx == i + 1 else rr if idx == i - 1 else idx % 4
                ws.append(v if idx == i else 3 * D(idx) + 40 + 4 * idx + r)
            out.append(ws)
    return out


def top_lists():
    big = lambda i, r: D(i) + 40 + r  # noqa: E731
    t4s = [big(3, 0), big(3, 1), 0, 1, D(3) - 1]
    t3s = [big(2, 0), big(2, 1), big(2, 2), big(2, 3), 0, 1, 2, D(2) - 1, D(2)]
    return [[D(4) + 50, t4, t3, t2, t1] for t4 in t4s for t3 in t3s for t2 in range(48) for t1 in range(3)]


# right-end visits of the run from blank tape from the second on (README table, E form; D form: last block + 1)
REAL = [[28, 420], [100, 4, 411], [88, 82, 405], [358, 61, 396], [388, 262, 37, 387],
        [1540, 4, 166, 13, 378], [856, 1330, 489], [388, 760, 1306, 480], [1540, 4, 664, 1282, 471],
        [1528, 1162, 571, 1258, 462], [6118, 781, 475, 1234, 453], [6148, 4582, 397, 379, 1210, 444],
        [24580, 4, 3046, 13, 283, 1186, 435], [2296, 24010, 3187, 1162, 426], [6148, 760, 23626, 3091, 1138, 417],
        [15244, 2338, 23245, 2995, 1114, 408], [24580, 9100, 802, 22861, 2899, 1090, 399]]


def verify():
    bad = 0
    for a, b in zip(REAL, REAL[1:]):
        words = [(x - 1) // 3 for x in a[:-1] + [a[-1] + 1]]
        k, res = cycle(words)
        exp = [(x - 1) // 3 for x in b[:-1] + [b[-1] + 1]]
        ok = k == 'list' and res == exp
        bad += not ok
        print('ok ' if ok else 'BAD', words, '->', res)
    print('summary', len(REAL) - 1, 'cycles,', bad, 'mismatches')


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'exhaustive':
        scan(list(itertools.product(range(int(a[2])), repeat=int(a[1]))))
    elif a[0] == 'random':
        scan(rand_lists(int(a[1]), int(a[2]), int(a[3])))
    elif a[0] == 'level':
        scan(level_lists(int(a[1])))
    elif a[0] == 'top':
        scan(top_lists())
    elif a[0] == 'verify':
        verify()
    else:
        print(__doc__)
