"""Where can a halt come from?  Perturb the timers of a real arrival tape and run on with the exact accelerator.

The tape at an arrival (head at the right end, facing blank tape) ends with timers: runs of the word 111110 parted
by 1^7 0, T_n ... T_2 T_1, then 1^8 0.  Timer k from the right end loses 2*4^(k-1) words per arrival (pskip.py).
This script takes the real tape at arrival N (exact regaccel run from blank tape), overwrites block counts of some
timers, runs H more arrivals with tools/py/bbtools/regaccel.py (exact), and reports which variants halt.  Counts
are regaccel block counts (6-cell blocks); for the T_1/T_2 runs of these machines a block count is the word count
plus 1 (checked against ratrack.decode).

modes
  grid N H A0:A1 B0:B1      T_1 := a, T_2 := b for a in A0..A1-1, b in B0..B1-1 (a table; Hk = halt after k arrivals)
  pair N H p A1,A2.. O1,O2..  timer p := a and timer p+1 := 4a + o
  fuzz N H TRIALS NT HI SEED  the lowest NT timers set to random values in 1..HI
add 'mirror' to run the mirrored table (for 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC, the same table started in C).

usage: python3 haltscreen.py MACHINE MODE ARGS... [mirror]
  e.g. python3 haltscreen.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB grid 44 25 1:10 1:41
       python3 haltscreen.py 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC grid 12 25 1:7 1:30 mirror
Trust: every run is exact regaccel (trusted computation); which perturbed tapes are reachable is not claimed.
"""
import copy
import os
import random
import sys
import threading

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, '..', '..', '..', 'tools', 'py', 'bbtools'))
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
import regaccel as RA  # noqa: E402


def arrive(s):
    while True:
        if len(s.R) == 1 and s.d == 1:
            s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
        else:
            s.q = s.E(s.L, s.R, 1, s.q, s.d, None)
            s.d = 1
        if len(s.R) == 1 and s.d == 1:
            return


def tape_at(m, n):
    s = RA.Sim(m, 6)
    for _ in range(n):
        arrive(s)
    return copy.deepcopy(s.L), s.q


def timers(L):
    """indices of the timer blocks in L, lowest timer (T_1) first"""
    return [j for j in range(len(L) - 1, 0, -1) if isinstance(L[j][1], int) and L[j][1] >= 2]


def run(m, L, q, h):
    s = RA.Sim(m, 6)
    s.L, s.q, s.d, s.R = copy.deepcopy(L), q, 1, [[0, RA.INF]]
    try:
        for k in range(h):
            arrive(s)
    except RA.Halt:
        return 'H%d' % k
    return '.'


def main():
    args = [a for a in sys.argv[1:] if a != 'mirror']
    m, mode = args[0], args[1]
    if 'mirror' in sys.argv[1:]:
        m = RA.mirror(m)
    n, h = int(args[2]), int(args[3])
    L, q = tape_at(m, n)
    ti = timers(L)
    print('arrival', n, 'timer block counts from T_1 up:', [L[j][1] for j in ti][:10], flush=True)
    if mode == 'grid':
        ra = range(*map(int, args[4].split(':')))
        rb = range(*map(int, args[5].split(':')))
        print('T_1 \\ T_2', ' '.join(str(b) for b in rb))
        for a in ra:
            row = []
            for b in rb:
                L2 = copy.deepcopy(L)
                L2[ti[0]][1], L2[ti[1]][1] = a, b
                row.append(run(m, L2, q, h))
            print(a, ' '.join(row), flush=True)
    elif mode == 'pair':
        p = int(args[4])
        for a in map(int, args[5].split(',')):
            row = []
            for o in map(int, args[6].split(',')):
                L2 = copy.deepcopy(L)
                L2[ti[p - 1]][1], L2[ti[p]][1] = a, 4 * a + o
                row.append('%d:%s' % (o, run(m, L2, q, h)))
            print(a, ' '.join(row), flush=True)
    elif mode == 'fuzz':
        trials, nt, hi = int(args[4]), int(args[5]), int(args[6])
        random.seed(int(args[7]))
        halts = 0
        for t in range(trials):
            L2 = copy.deepcopy(L)
            vals = [random.randint(1, hi) for _ in range(nt)]
            for j, v in zip(ti[:nt], vals):
                L2[j][1] = v
            r = run(m, L2, q, h)
            if r != '.':
                halts += 1
                print(t, 'T_1.. =', vals, r, flush=True)
        print('trials', trials, 'halts', halts)


if __name__ == '__main__':
    sys.setrecursionlimit(1000000)
    threading.stack_size(512 * 1024 * 1024)
    th = threading.Thread(target=main)
    th.start()
    th.join()
