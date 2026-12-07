"""A first refill calculator: one epoch of the top gap from five numbers, checked against the run.

State before an epoch with top countdown A (from A = 120725 on, see README "Why the deficit has been 0"):
  o      zeros before the first leaf (4 or 6),
  a1, b1 the first leaf (the rounds the last fresh leaf still owes, and its right run),
  fprev  the size of the last fresh leaf (the unit that a1 belongs to).

One epoch:
  1. a1 makes all its rounds in the top gap of 2A + 2 zeros.
  2. It dies; its death gap has g1 = 2 fprev - 4 zeros and holds the sub-run cut by the rule of py/subrun.py. If that
     cut is on a round boundary (6 zeros left), the cut leaf eats the block and d1 = its rounds owed, else d1 = 0.
  3. The block is spawned as the fresh leaf f = 3 a1 + b1 + 2 - d1. It starts 10 zeros after a1's last round, and if
     it cannot finish it makes kf = (g0 - start - z) / 6 rounds, z = 6 + ((g0 - start) mod 6) zeros are left, and
  4. A' = 3A + 2, o' = z - 4, a1' = f - kf - o', b1' = 3 kf + z, fprev' = f.

This ignores the frames below a1: when one of them still has rounds to make after a1's death (the parent's half
step), it uses the death gap first and the prediction of f fails. The script prints, per epoch, whether each
predicted number matches the run.

Usage:  python3 refillcalc.py STEPS      (2e18: 30 s, 2e21: 8 min)
"""
import sys
import msim
from subrun import leaves

L = leaves(80)

def cut(g):
    """the sub-run in a gap of g zeros: (K, zeros left, rounds made by leaf K, rounds it owes)"""
    P = 0; k = 0
    while P + 6 * L[k] + 6 <= g:
        P += 6 * L[k] + 10; k += 1
    z = 6 + ((g - 4 * k) % 6); made = (g - P - z) // 6
    return k + 1, z, made, L[k] - made

def step(A, o, a1, b1, fprev):
    g0 = 2 * A + 2
    K, z1, made, owed = cut(2 * fprev - 4)
    d1 = owed if z1 == 6 else 0
    f = 3 * a1 + b1 + 2 - d1
    start = o + 6 * a1 + 10
    fits = start + 6 * f + 6 <= g0
    z = 6 + ((g0 - start) % 6); kf = (g0 - start - z) // 6
    return dict(A=3 * A + 2, o=z - 4, a1=f - kf - (z - 4), b1=3 * kf + z, fprev=f, f=f, kf=kf, z=z, fits=fits)

def observed(maxsteps):
    ev = []
    def log(kind, steps, A, b, n, k):
        if k >= 1 and kind == 'gap' and n > 1000: ev.append((steps, A, b, n, k))
    msim.LOG = log
    ep = msim.epochs(maxsteps, out=lambda *a: None)
    msim.LOG = None
    D = []
    for e in range(len(ep) - 1):
        st, A = ep[e][1], ep[e][2]; st2 = ep[e + 1][1]
        rem = 2 * A + 2; ch = []
        for s_, a, b, n, k in ev:
            if st < s_ < st2 and 0 <= rem - n < 200:
                ch.append((rem - n, a, b, k)); rem = n - 6 * k
        D.append(dict(A=A, A2=ep[e + 1][2], chain=ch, z=rem))
    return D

def main(maxsteps):
    D = observed(maxsteps)
    for i in range(1, len(D) - 1):
        p, d, n = D[i - 1], D[i], D[i + 1]
        if d['A'] < 120000 or len(d['chain']) != 2 or len(p['chain']) != 2 or len(n['chain']) != 2: continue
        (o, a1, b1, _), (_, f, _, kf) = d['chain']
        r = step(d['A'], o, a1, b1, p['chain'][1][1])
        no, na1, nb1, _ = n['chain'][0]
        marks = ['%s %s' % (name, 'ok' if r[key] == val else 'MISS (%d, run %d)' % (r[key], val))
                 for name, key, val in (("A'", 'A', d['A2']), ('f', 'f', f), ('kf', 'kf', kf), ('z', 'z', d['z']),
                                        ("a1'", 'a1', na1), ("b1'", 'b1', nb1), ("o'", 'o', no))]
        print('A=%d: %s' % (d['A'], ', '.join(marks)))

if __name__ == '__main__':
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 2e18)
