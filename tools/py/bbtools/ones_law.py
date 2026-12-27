"""Exact laws of the form: the number of 1s on the tape, counted with weights that depend on the cell's position mod r, is
fixed mod p by the state and the head's position mod r.

Such a law holds along the whole run if and only if every transition keeps it: writing b' for b at position x and going from
state q to q' at x + d needs  w(x)(b' - b) + s(q', x + d) - s(q, x) = 0  mod p.  These are linear equations in the weights w and
the offsets s, solved here over the field of p elements.  A law with w = 0 says only something about the head's position
and is not listed.  Any law found is a proof (one line per transition), not an observation.

usage: python3 -m bbtools.ones_law MACHINE ...      (or - for a list on standard input); a tenth of a second a machine
"""
import sys

PRIMES, PERIODS = (2, 3, 5, 7), (1, 2, 3, 4, 5, 6)


def table(name):
    out = {}
    for q, part in enumerate(name.split('_')):
        for b in (0, 1):
            t = part[3 * b:3 * b + 3]
            if t[2] in 'ABCDEF':
                out[q, b] = int(t[0]), 1 if t[1] == 'R' else -1, 'ABCDEF'.index(t[2])
    return out


def nullspace(rows, n, p):
    """A basis of the vectors v with row . v = 0 mod p for every row."""
    pivots = {}
    for row in rows:
        row = [x % p for x in row]
        for c, r in pivots.items():
            if row[c]:
                k = row[c]
                row = [(x - k * y) % p for x, y in zip(row, r)]
        c = next((i for i, x in enumerate(row) if x), None)
        if c is None:
            continue
        inv = pow(row[c], -1, p)
        row = [x * inv % p for x in row]
        for e, r in pivots.items():
            if r[c]:
                k = r[c]
                pivots[e] = [(x - k * y) % p for x, y in zip(r, row)]
        pivots[c] = row
    basis = []
    for free in range(n):
        if free not in pivots:
            v = [0] * n
            v[free] = 1
            for c, r in pivots.items():
                v[c] = -r[free] % p
            basis.append(v)
    return basis


def laws(name, p, r):
    """The weight vectors (w(0), ..., w(r-1)) of a basis of the laws mod p with period r, w not 0, each with its offsets s."""
    rows, n = [], 7 * r                     # unknowns: w(x), then s(q, x)
    for (q, b), (w, d, t) in table(name).items():
        for x in range(r):
            row = [0] * n
            row[x] += w - b
            row[r + t * r + (x + d) % r] += 1
            row[r + q * r + x] -= 1
            rows.append(row)
    out = []
    for v in nullspace(rows, n, p):         # keep those whose weights are not a combination of the ones kept before
        if len(nullspace([w for w, _ in out] + [v[:r]], r, p)) == r - len(out) - 1:
            out.append((v[:r], [v[r + q * r:r + q * r + r] for q in range(6)]))
    return out


def holds(name, p, r, law, steps=20000):
    """Does the run from blank tape keep the law?  (It must; this tests the program.)"""
    (w, s), rule = law, table(name)
    tape, x, q, count = {}, 0, 0, 0
    for _ in range(steps):
        if (count + s[q][x % r] - s[0][0]) % p:
            return False
        b = tape.get(x, 0)
        c, d, t = rule[q, b]
        count += w[x % r] * (c - b)
        tape[x] = c
        x, q = x + d, t
    return True


def main(names):
    for name in names:
        found = []
        for p in PRIMES:
            for r in PERIODS:
                if any(q == p and r % e == 0 for q, e, _ in found):
                    continue                # a multiple of a period already listed
                got = laws(name, p, r)
                if got:
                    found.append((p, r, got))
        for p, r, got in found:
            assert all(holds(name, p, r, law) for law in got), name
            print('%s mod %d, period %d, weights %s%s' % (name, p, r, ' '.join(str(tuple(w)) for w, _ in got),
                  '; by state A to F: %s' % ' '.join(str((got[0][1][0][0] - s[0]) % p) for s in got[0][1]) if r == 1 else ''))


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.stdin.read().split() if sys.argv[1] == '-' else sys.argv[1:])
