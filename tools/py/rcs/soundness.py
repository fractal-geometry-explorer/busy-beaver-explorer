"""Soundness test for rcs.py: random machines that halt late (found by direct simulation) must never get CLOSED.

usage: python3 soundness.py NSTATES COUNT MINSTEPS MAXSTEPS SEED   (prints every machine tried and the verdict)
       python3 soundness.py FILE        (machines from a file, one per line: TEXT [STEPS]; e.g. from rh.c)
Each halting machine is run through several settings of rcs.py; any CLOSED on a halting machine is a bug.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rcs  # noqa: E402

SETTINGS = [
    dict(words=['1', '0'], P=2, T=3, RUNMIN=2, N=3, RAD=4, CHECK=''),
    dict(words=['1', '0', '10'], P=2, T=4, RUNMIN=2, N=3, RAD=6, CHECK=''),
    dict(words=['10', '11', '00'], P=3, T=6, RUNMIN=3, N=3, RAD=6, CHECK=''),
    dict(words=['1', '0', '01', '10'], P=4, T=6, RUNMIN=2, N=2, RAD=4, CHECK=''),
    dict(words=['1', '0'], P=2, T=4, RUNMIN=2, N=2, RAD=2, CHECK='', LITMAX=1),
    dict(words=['1', '0', '110'], P=3, T=5, RUNMIN=2, N=3, RAD=3, CHECK='A', LITMAX=2),
]


def rand_machine(n, rng):
    gs = []
    halt = (rng.randrange(n), rng.randrange(2))
    for s in range(n):
        g = ''
        for y in range(2):
            if (s, y) == halt:
                g += '---'
            else:
                g += rng.choice('01') + rng.choice('LR') + 'ABCDEF'[rng.randrange(n)]
        gs.append(g)
    gs[0] = '1R' + 'B' + gs[0][3:] if gs[0][:3] != '---' else gs[0]
    return '_'.join(gs)


def halts_at(text, maxsteps):
    M = rcs.Machine.parse(text)
    tape = {}
    h = q = 0
    for t in range(maxsteps):
        tr = M.table[q][tape.get(h, 0)]
        if tr is None:
            return t + 1
        tape[h] = tr[0]
        h += tr[1]
        q = tr[2]
    return None


def from_file(path):
    found = bugs = 0
    for line in open(path):
        if not line.strip():
            continue
        m = line.split()[0]
        t = halts_at(m, 10 ** 6)
        if t is None:
            print(m, 'does not halt in 10^6 steps: skipped')
            continue
        found += 1
        for st in SETTINGS:
            spec = rcs.Spec(m, **st)
            s = rcs.Search(spec)
            s.add((('$',), 0, ('$',)))
            ok = s.run(maxproc=20000, log=lambda x: None)
            if ok:
                bugs += 1
            print(m, t, st['words'], 'CLOSED' if ok else ('fail ' + s.fails[0][1][:20] if s.fails else 'limit'),
                  flush=True)
    print('halting machines %d, settings %d, bugs (CLOSED on a halter) %d' % (found, len(SETTINGS), bugs))


def main():
    if len(sys.argv) == 2:
        return from_file(sys.argv[1])
    n, count, lo, hi, seed = int(sys.argv[1]), int(sys.argv[2]), int(float(sys.argv[3])), int(float(sys.argv[4])), \
        int(sys.argv[5])
    rng = random.Random(seed)
    found = 0
    bugs = 0
    tried = 0
    while found < count:
        m = rand_machine(n, rng)
        t = halts_at(m, hi)
        tried += 1
        if t is None or t < lo:
            continue
        found += 1
        for st in SETTINGS:
            spec = rcs.Spec(m, **st)
            s = rcs.Search(spec)
            s.add((('$',), 0, ('$',)))
            ok = s.run(maxproc=20000, log=lambda x: None)
            v = 'CLOSED' if ok else ('fail ' + s.fails[0][1][:20] if s.fails else 'limit')
            if ok:
                bugs += 1
            print(m, t, st['words'], v, flush=True)
    print('halting machines %d (of %d tried), settings %d, bugs (CLOSED on a halter) %d' % (found, tried,
                                                                                         len(SETTINGS), bugs))


if __name__ == '__main__':
    main()
