"""The junk behind the ones in a long run, and how much of it junk.py covers.
usage: python3 junkruns.py BITS        (1000: 11 s; 6000: 64 s)

At every phase start (front 0 0 N rest, N >= 72, a front of lean/EndTable.lean) of the accelerated run the numbers behind N are
compared with the kinds of junk.py; for the others the first numbers are printed, with their count."""
import sys
import time
from collections import Counter
from fastrun import ONE, shape, step, try_jump
from junk import FAR, KINDS

HOME = [((0, ()), (3, ()))] + [((a, ()), ONE) for a in (6, 4)]


def homes(maxbits):
    """The lists at the visits of the left end, as runs (number, count), behind the fixed prefix."""
    q, l, r, seen, ms = 'A', [], [], {}, 0
    while True:
        if q == 'A' and l and l[-1][0] == ONE:
            sh = shape(q, l, r)
            if sh in seen and ms - seen[sh] < 2000:
                o = try_jump(q, l, r, ms - seen[sh])
                if o and o != 'INF':
                    l, r, _ = o
                    seen = {}
                    continue
            seen[sh] = ms
        q, _ = step(q, l, r)
        ms += 1
        if q == 'E' and l == [(ONE, ONE)] and len(r) > 4 and r[:-4:-1] == HOME and r[-4][0] == (5, ()):
            R = [(v[0], n[0]) for v, n in reversed(r)]
            n = R[3][1]
            yield ([(5, n - 1)] if n > 1 else []) + R[4:]
        if len(seen) > 5000: seen = {}
        if ms % 2000 == 0 and max(max(v[0].bit_length(), n[0].bit_length()) for v, n in l + r) > maxbits: return


def phase(R):
    """(words K in front, N, rest) for a phase start."""
    i = next((i for i, (v, _) in enumerate(R) if v >= 72), None)
    if i is None or i == 0 or R[i - 1][0] != 0 or R[i - 1][1] != 2: return
    f = R[:i - 1]
    if f and f[-1][0] == 6 and len(f) > 1:
        if f[-1][1] > 2: return
        f = f[:-1]
    if f and not (len(f) == 2 and f[0][0] == 6 and f[1][0] == 4 and f[1][1] <= 2): return
    v, n = R[i]
    return (f[0][1] if f else None), v, ([(v, n - 1)] if n > 1 else []) + R[i + 1:]


def strip(R, J):
    R = [list(x) for x in R]
    for a in J:
        if not R or R[0][0] != a: return
        R[0][1] -= 1
        if R[0][1] == 0: R.pop(0)
    return [tuple(x) for x in R]


def kind(R, N):
    for k in sum(KINDS, []):
        pre, g, tail = k
        X = strip(R, pre)
        if X is not None and g is not None:
            X = X[1:] if X and X[0][0] == 5 and X[0][1] >= g + 2 and (X[0][1] - g) % 2 == 0 else None
        if X is None: continue
        if tail is not None:
            if strip(X, tail) == []: return str(k)
        elif len(X) > 2 and X[0][0] == 6 and X[0][1] >= 3 and X[1] == (0, 2): return str(k)
    for J in FAR:  # in front of a list of words with separators (far_lev)
        X = strip(R, J)
        i = next((i for i, (v, _) in enumerate(X or []) if v not in (4, 6)), 0)
        if i and X[0][0] == 6 and X[i] == (0, 2) and X[i - 1][0] == 6 and X[i - 1][1] >= N // 12 + 16: return f'far {J}'


def main(bits):
    t, total, used, rest, small = time.time(), 0, Counter(), Counter(), 0
    for R in homes(bits):
        p = phase(R)
        if not p: continue
        total += 1
        K, N, X = p
        k = kind(X, N)
        if k and N >= 126 and (K is None or K >= 4): used[k] += 1
        elif k: small += 1
        else: rest[' '.join(('N' if v >= 72 else str(v)) + ('' if n == 1 else f'^{n}' if n < 8 else '^even' if n % 2 == 0 else '^odd')
                            for v, n in X[:next((i for i, x in enumerate(X) if x[0] == 6 and x[1] >= 8), 98) + 1])] += 1
    print(f'{total} phase starts, {sum(used.values())} covered, {small} with N < 126 or K < 4, {time.time() - t:.0f} s')
    for name, c in (('covered', used), ('not covered', rest)):
        print(name)
        for a, b in c.most_common(30): print(f'{b:7} {a}')


if __name__ == '__main__': main(int(sys.argv[1]))
