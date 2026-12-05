"""Shape screen of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA: does any tape of the counter shape halt?

At every moment the head, in state B, stands on the blank cell just right of the tape, read the tape in two-cell
symbols P = 01, Q = 11 (aligned to the right end) and group it as P^p Q^q, written p.q.  The run from blank tape
then shows a short irregular left part (1.4 followed by a few groups) and a counter: the digits a = 2.5, b = 2.1,
c = 3.4, d = 4.3, the walls 2.3 (and 3.5), between runs of the background word W = 2.2 (01011111), and the end
1.0 or 3.0.  This is the picture of the machine with the same table, 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.

Modes (each prints the outcomes, and every tape that halts):

  random SEED N STEPS NTOK ALPHA KMIN KMAX PREFIXES
      N random tapes  1.4 PREFIX t1 W^k1 t2 W^k2 ... tNTOK W^kNTOK END  with tokens t from ALPHA (letters a b c d,
      w = 2.3, x = 3.5, y = 2.4, z = 3.3, u = 2.6), run lengths k in KMIN..KMAX, END 1.0 or 3.0, PREFIX one of the
      comma-separated letter strings (e.g. a,ub), each run STEPS steps from state B just right of the tape.
  shrink SEED N STEPS RUNMAX [SIM_STEPS]
      N tapes of the run from blank tape (B-at-the-right moments up to SIM_STEPS steps, default 3e8), with every W run
      replaced by a random length 1..RUNMAX and every digit after the first two groups replaced by a random digit.

usage: gcc -O2 -o /tmp/batchrun tools/c/batchrun.c && gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
       python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/shape_screen.py random 1 300 20000000 20 abcdwx 0 3 a,ub
"""
import random
import re
import subprocess
import sys
from collections import Counter

M = '1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
BATCH, TMRUN = '/tmp/batchrun', '/tmp/tmrun'
NAMES = {'a': (2, 5), 'b': (2, 1), 'c': (3, 4), 'd': (4, 3), 'w': (2, 3), 'x': (3, 5), 'y': (2, 4), 'z': (3, 3),
         'u': (2, 6)}
DIG = [(2, 5), (2, 1), (3, 4), (4, 3)]


def enc(groups):
    return ''.join('01' * p + '11' * q for p, q in groups).lstrip('0')


def show(groups):
    return ' '.join('%d.%d' % g for g in groups)


def run(tapes, steps):
    inp = ''.join('%s %d\n' % (c, len(c)) for c in tapes)
    out = subprocess.run([BATCH, M, 'B', str(steps)], input=inp, capture_output=True, text=True, check=True).stdout
    return out.split('\n')[:len(tapes)]


def left_cells(line):
    out = []
    for tok in line.split()[1:]:
        m = re.fullmatch(r'(?:([A-F])>)?([01])(?:\^(\d+))?', tok)
        if m.group(1):
            break
        out.append(m.group(2) * int(m.group(3) or 1))
    return ''.join(out)


def groups_of(cells):
    if len(cells) % 2:
        cells = '0' + cells
    syms = [cells[i:i + 2] for i in range(0, len(cells), 2)]
    out, i = [], 0
    while i < len(syms):
        p = q = 0
        while i < len(syms) and syms[i] == '01':
            p += 1; i += 1
        while i < len(syms) and syms[i] == '11':
            q += 1; i += 1
        if p == q == 0:
            out.append((0, 0)); i += 1          # a 00 pair (only in the blank margin)
        else:
            out.append((p, q))
    while out and out[0] == (0, 0):
        out.pop(0)
    return out


def report(gs, res):
    print(Counter(r.split()[0] for r in res))
    for g, r in zip(gs, res):
        if r.startswith('HALT'):
            print(r, show(g))


def mode_random(seed, n, steps, ntok, alpha, kmin, kmax, prefixes):
    random.seed(seed)
    gs = []
    for _ in range(n):
        g = [(1, 4)] + [NAMES[c] for c in random.choice(prefixes)]
        for _ in range(ntok):
            g.append(NAMES[random.choice(alpha)])
            g += [(2, 2)] * random.randint(kmin, kmax)
        g.append(random.choice([(1, 0), (3, 0)]))
        gs.append(g)
    report(gs, run([enc(g) for g in gs], steps))


def mode_shrink(seed, n, steps, runmax, sim_steps):
    out = subprocess.run([TMRUN, M, str(sim_steps), 'at', 'B', 'R', '100000000'], capture_output=True, text=True,
                         check=True).stdout
    lines = [l for l in out.split('\n') if l[:1].isdigit()]
    random.seed(seed)
    gs = []
    for _ in range(n):
        g0 = groups_of(left_cells(random.choice(lines)))
        g, i = [], 0
        while i < len(g0):
            if g0[i] == (2, 2):
                while i < len(g0) and g0[i] == (2, 2):
                    i += 1
                g += [(2, 2)] * random.randint(1, runmax)
                continue
            t = g0[i]
            if len(g) >= 2 and t in DIG:
                t = random.choice(DIG)
            g.append(t); i += 1
        gs.append(g)
    report(gs, run([enc(g) for g in gs], steps))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'random':
        mode_random(int(a[1]), int(a[2]), int(float(a[3])), int(a[4]), a[5], int(a[6]), int(a[7]), a[8].split(','))
    elif a[0] == 'shrink':
        mode_shrink(int(a[1]), int(a[2]), int(float(a[3])), int(a[4]), int(float(a[5])) if len(a) > 5 else 300000000)
    else:
        sys.exit(__doc__)
