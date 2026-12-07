"""The sub-run in a gap: where it is cut, and with how many zeros left.

When a leaf dies, the erase leaves a gap of zeros, and a fresh unit `0 0 0 1 (10)^1` starts a sub-run in it. In
every such gap of g >= 3000 zeros in the run, the top gap jumps of the sub-run (the ones on the gap itself) are the
leaves a_1, a_2, ... = 1, 5, 16, 46, then a_{k+1} = 3 a_k + 2 (so a_k + 1 = 47 * 3^(k-4) for k >= 4): leaf 1 starts
at the gap's first zero, each leaf k makes all its a_k rounds (6 zeros a round), and between two leaves 10 zeros go
to the death and the spawn. Leaf K, the first one that cannot make all its rounds (the gap jump keeps at least 6
zeros), is cut, and the zeros left when its jump stops are

    6 + ((g - 4 (K - 1)) mod 6)

(6: a round boundary, the leaf then eats the block after the gap; 8 or 10: the block is spawned as a new unit).
This script checks the rule on every such gap of the exact run of msim.py.

Usage:  python3 subrun.py STEPS        (1e18: about 2 minutes, 44 gaps)
"""
import sys
import msim

def leaves(n):
    a = [1, 5, 16, 46]
    while len(a) < n: a.append(3 * a[-1] + 2)
    return a

def predict(g):
    """(K, zeros left) for a gap of g zeros"""
    a = leaves(60); P = 0; k = 0
    while P + 6 * a[k] + 6 <= g:
        P += 6 * a[k] + 10; k += 1
    return k + 1, 6 + ((g - 4 * k) % 6)

def main(maxsteps):
    ev = []
    def log(kind, steps, A, b, n, k):
        if k >= 1 and kind == 'gap': ev.append((steps, A, b, n, k))
    msim.LOG = log
    s = msim.Sim(); msim.run(s, until_steps=maxsteps)
    msim.LOG = None
    seq = leaves(60); ok = bad = other = 0
    for i, x in enumerate(ev):
        if not (x[1] == 1 and x[2] == 0 and x[3] >= 3000): continue
        g = x[3]; rem = g; ch = []
        for y in ev[i:]:
            if 0 <= rem - y[3] < 40:
                ch.append((rem - y[3], y[1], y[2], y[4])); rem = y[3] - 6 * y[4]
                if y[4] < y[1]: break
        K = len(ch)
        plain = ([c[1] for c in ch] == seq[:K] and all(c[2] == 0 for c in ch)
                 and [c[0] for c in ch] == [0] + [10] * (K - 1))
        if not plain:
            other += 1; print('not of this shape: gap %d, leaves %s' % (g, [c[1] for c in ch])); continue
        if predict(g) == (K, rem): ok += 1
        else:
            bad += 1; print('MISMATCH gap %d: run K=%d left %d, rule %s' % (g, K, rem, predict(g)))
    print('run to step %d: %d gaps follow the rule, %d do not, %d of another shape' % (s.steps, ok, bad, other))

if __name__ == '__main__':
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 1e15)
