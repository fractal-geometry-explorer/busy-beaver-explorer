"""The right end of the tape as a residue: k = the number of trailing 1 digits of W at an overflow event.

The last block of 1s is then 2k cells long, so by `lean/EdgeHalt.lean` (`edge_stops`) a sweep that reaches it in E
halts exactly when k = 2 (mod 3).  For the sibling 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC (`halts_iff_edge`) the
condition is the same, k = 2 (mod 3).

usage:
  python3 endres.py count EVENTS                     k mod 3 over the events of a run (`accel.py run T EVENTS`)
  python3 endres.py vary EVENTS GAP [T0 [MACHINE]]   for each event at step >= T0 whose transition to the next event
        visits the right end (and takes at most GAP steps), replace the trailing run by k' = 1..9 ones, run to the
        next event with c/evsim (exact), and print the right-end arrivals and the next event's k, or HALT

EVENTS lines are `steps z W`.  Build the simulator first: gcc -O2 -o evsim c/evsim.c (run from this folder's parent,
or set EVSIM).
"""
import os
import re
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
EVSIM = os.environ.get('EVSIM', os.path.join(HERE, '..', 'evsim'))
MACHINE = "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB"


def k(W):
    return len(W) - len(W.rstrip('1'))


def read(path):
    out = []
    for line in open(path):
        p = line.split()
        if len(p) == 3 and p[0].isdigit():
            out.append((int(p[0]), int(p[1]), p[2]))
    return out


def run(z, W, maxsteps, machine):
    out = subprocess.run([EVSIM, '1', str(maxsteps), machine], input='%d %s\n' % (z, W),
                         capture_output=True, text=True).stdout.split('\n')
    ends = ''.join(l.split()[1] for l in out if l.startswith('END'))
    evs = [l.split() for l in out if l and l[0].isdigit()]
    halt = any(l.startswith('HALT') for l in out)
    return ends, ((int(evs[0][1]), evs[0][2]) if evs else None), halt


def main():
    if len(sys.argv) == 3 and sys.argv[1] == 'count':
        ev = read(sys.argv[2])
        print('%d events to step %.4g; k: %s; k mod 3: %s' % (
            len(ev), ev[-1][0], dict(sorted(Counter(k(W) for _, _, W in ev).items())),
            dict(sorted(Counter(k(W) % 3 for _, _, W in ev).items()))))
    elif len(sys.argv) >= 4 and sys.argv[1] == 'vary':
        ev = read(sys.argv[2]); gap = float(sys.argv[3])
        t0 = float(sys.argv[4]) if len(sys.argv) > 4 else 0
        machine = sys.argv[5] if len(sys.argv) > 5 else MACHINE
        for (t, z, W), (t2, _, _) in zip(ev, ev[1:]):
            if t < t0 or t2 - t > gap:
                continue
            real = run(z, W, 4 * (t2 - t), machine)
            if not real[0]:
                continue
            kk = k(W); base = W[:len(W) - kk]
            slots = len(re.search(r'((?:11[01])*)$', base).group(1)) // 3
            row = []
            for k2 in range(1, 10):
                ends, nx, halt = run(z, base + '1' * k2, 4 * (t2 - t) + 10**6, machine)
                row.append('k%d:%s' % (k2, 'HALT' if halt else '%s>%s%d' % (ends, 'R' if nx[0] < z else 'c', k(nx[1]))))
            print('%.4g z=%d k=%d slots=%d real=%s next k=%d |' % (t, z, kk, slots, real[0], k(real[1][1])), ' '.join(row))
            sys.stdout.flush()
    else:
        print(__doc__)
        sys.exit(2)


if __name__ == '__main__':
    main()
