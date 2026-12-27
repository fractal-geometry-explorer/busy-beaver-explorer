"""Which features of the unit list matter?  usage: python3 perturb.py snap.txt   (needs ./runtok, built from runtok.c)

A: real tapes (left-end visits near step 10^8) with every gap of 16 cells or more changed: by a multiple of 4,
   reset to a short length with the same residue mod 4, by a multiple of 2, or by any amount.
B: random lists of units (every k even up to 14, j = 2 or 4) with random even gaps of the given range.
Each tape is run for the given number of steps from the left end in state C; the script counts halts."""
import random, subprocess, collections, sys, os
here = os.path.dirname(os.path.abspath(__file__))
def run(lines, steps):
    out = subprocess.run([os.path.join(here, 'runtok'), steps], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split('\n')
    return ['HALT' in l for l in out[:len(lines)]]
rng = random.Random(1)
src = [l for l in open(sys.argv[1]) if l.strip() and 9e7 < int(l.split()[0]) < 1.1e8][::40][:8]
names = ['gaps + 4n', 'gaps reset to 16..136, same residue mod 4', 'gaps + 2n', 'gaps + n (parity broken)']
for mode in range(4):
    lines = []
    for t in range(100):
        f = rng.choice(src).split()[1:]; g = []
        for i, x in enumerate(f):
            if x.isdigit() and int(x) >= 16 and i > 0:
                v = int(x)
                if mode == 0: v += 4 * rng.randint(0, 50)
                elif mode == 1: v = 16 + v % 4 + 4 * rng.randint(0, 30)
                elif mode == 2: v += 2 * rng.randint(0, 50)
                else: v += rng.randint(0, 50)
                g.append(str(v))
            else: g.append(x)
        lines.append(' '.join(g))
    print("A  %-45s halts %3d of 100 in 3e8 steps" % (names[mode], sum(run(lines, '3e8'))))
types = [(k, j) for k in range(0, 16, 2) for j in (2, 4)]
for gmax in (200, 20, 4):
    lines = []
    for t in range(1500):
        f = [str(2 * rng.randint(0, 100) + 1)]; nu = rng.randint(1, 10)
        for u in range(nu):
            k, j = rng.choice(types); f.append('I3')
            if k: f.append(str(k))
            f.append('O%d' % j)
            f.append('15' if u == nu - 1 else str(2 * rng.randint(0, gmax)))
        lines.append(' '.join(x for x in f if x != '0'))
    h = run(lines, '1e7')
    print("B  random units, even gaps 0..%d: halts %d of 1500 in 1e7 steps" % (2 * gmax, sum(h)))
    for l, x in zip(lines, h):
        if x: print("     e.g.", l); break
