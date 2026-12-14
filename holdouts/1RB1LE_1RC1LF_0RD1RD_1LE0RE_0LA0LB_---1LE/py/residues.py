"""The open list statement as a statement about timer residues (14 December 2026).

lean/Cycle.lean and lean/SixLaw.lean reduce both twins to: the list map from the start list never reaches an overflow
with an even run of 8 or more.  In the timer view (README, 8 December) an overflow is a vector
V = v(k) ... v(1) v(0) (entry at place j from the right), and a cycle without run-outs subtracts D(j) from place j,
D(0) = 3, D(j) = 2*4^j.  So between two refills the residue of place j modulo D(j) does not change, and it decides
at the refill whether the timer's run-out will be on the last pass (residue D(j) - 1), which leaves a -1 timer
(a run 6) at the next overflow.

  python3 py/residues.py staircase      runs of 8, 12 and 16 from adjacent places at residue D - 1, and the halt
                                        after the run 16 (needs ./vcycle, built from c/vcycle.c, in this folder)
  python3 py/residues.py closest FILE   for an output file of ./vcycle, the closest approach of every inner place to
                                        residue D - 1 (gap = D - 1 - (v mod D))
  python3 py/residues.py census N [SEED] [CYCLES]
                                        N perturbed copies of the real vectors of cycles 14 to 26 (one entry or all
                                        entries redrawn uniformly in [0, 2v + 8]), CYCLES cycles each (default 14):
                                        how many overflows have a run 6, and how many a run of 8 or more
"""
import collections
import os
import random
import subprocess
import sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
VC = os.path.join(ROOT, 'vcycle')


def D(j):
    return 3 if j == 0 else 2 * 4 ** j


def vcycle(V, cycles, timeout=None):
    try:
        out = subprocess.run([VC] + [str(v) for v in V], env={'MAXC': str(cycles)}, capture_output=True, text=True,
                             timeout=timeout).stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or '')
    return out


def vectors(out):
    return [list(map(int, l.split('V:')[1].split())) for l in out.splitlines()
            if ' V:' in l and not l.startswith(('SIX', 'UNMODELED'))]


def staircase():
    from listmap import tm_next
    from sixlaw import listOfV
    # places listed from the left; the last entry is place 0.  Places low..high hold D - 1, the others are large
    # and not at residue D - 1.
    for low, high, V in [(2, 3, [300000, 100000, 50000, 127, 31, 7000, 3001]),
                         (1, 4, [300000, 100000, 511, 127, 31, 7, 3001]),
                         (1, 6, [900000, 300000, 100000, 8191, 2047, 511, 127, 31, 7, 3001])]:
        out = vcycle(V, 1)
        six = [l for l in out.splitlines() if l.startswith('SIX')]
        print(f'places {low}..{high} at D - 1:', ' '.join(map(str, V)))
        print('   ', six[0] if six else 'no run of 6 or more')
        if six:
            W = vectors(out)[0]
            print('    next overflow vector', ' '.join(map(str, W)))
            if high - low + 1 >= 6:
                x = listOfV(W)
                r = tm_next(x, 10 ** 9)
                print('    the machine from that overflow (', len(x), 'runs, max run', max(x), '):',
                      r if isinstance(r, str) else 'left-end visit with %d runs' % len(r))


def closest(fn):
    rows = vectors(open(fn).read())
    best = {}
    for c, V in enumerate(rows):
        k = len(V)
        for i, x in enumerate(V):
            j = k - 1 - i
            if j == 0 or j == k - 1:
                continue
            gap = D(j) - 1 - x % D(j)
            if j not in best or gap < best[j][0]:
                best[j] = (gap, c, x)
    print(fn, len(rows), 'cycles')
    for j in sorted(best):
        g, c, x = best[j]
        print(f'  place {j:2d}  D = {D(j):9d}  smallest gap {g:8d} (cycle {c}, value {x})')


REAL = None


def _job(args):
    seed, cycles = args
    r = random.Random(seed)
    c = r.randint(14, 26)
    V = list(REAL[c])
    mode = r.choice(['one', 'all'])
    if mode == 'one':
        i = r.randrange(len(V))
        V[i] = r.randint(0, 2 * V[i] + 8)
    else:
        V = [r.randint(0, 2 * x + 8) for x in V]
    out = vcycle(V, cycles, timeout=60)
    runs = [w for l in out.splitlines() if l.startswith('SIX') for w in l.split(':')[1].split()]
    done = len(vectors(out))
    return seed, c, mode, done, runs, 'UNMODELED' in out, 'BAD' in out, V


def census(n, seed=0, cycles=14):
    global REAL
    REAL = vectors(vcycle([6], 27))
    tot = collections.Counter()
    ncyc = 0
    bigs = []
    with Pool(4) as p:
        for res in p.imap_unordered(_job, [(seed * 10 ** 6 + s, cycles) for s in range(n)]):
            s, c, mode, done, runs, unm, bad, V = res
            ncyc += done
            tot.update(runs)
            if unm or bad or any(int(w[3:]) >= 8 for w in runs):
                bigs.append(res)
    print(f'{n} perturbed vectors, {ncyc} cycles followed; overflows with a long run: {dict(tot)}')
    for b in bigs:
        print('  run of 8 or more:', b)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'staircase':
        staircase()
    elif cmd == 'closest':
        closest(sys.argv[2])
    elif cmd == 'census':
        census(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 0,
               int(sys.argv[4]) if len(sys.argv) > 4 else 14)
