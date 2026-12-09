"""Read a checkpoint of cpp/f10hunt.cpp (state.txt) and print the wall-chain statistics per doubling of the record
count, with the fit of the expected power-of-2 hits per doubling to A / (n + B).

    python3 hunt_stats.py ../cpp/state_2p34.txt

Columns: n (records 2^n .. 2^(n+1) - 1), records, wall chains, chains per record, expected hits in the bin
(sum over chains of 1 / (w ln 2), w the chain start), cumulative, mean chain length (halvings + 1), share of starts
within 0.01 of a power of two in log2 (2% for random numbers), mean and max number of blocks longer than 1.
"""
import math
import sys


def bins(path):
    out = []
    for line in open(path).read().split('\n')[3:]:
        p = line.split()
        if len(p) < 10:
            continue
        b, ch, rc, eh, near = int(p[0]), int(p[1]), int(p[2]), float(p[3]), int(p[4])
        sk, mk, vh = float(p[8]), int(p[9]), list(map(int, p[10:]))
        if rc:
            out.append(dict(n=b, recs=rc, chains=ch, eh=eh, near=near, sumk=sk, maxk=mk, vh=vh))
    return out


def fit(rows):
    """Least squares of 1/eh against n + 1/2: eh = A / (n + 1/2 + B') ; returns A and B = B' + 1/2."""
    xs = [r['n'] + 0.5 for r in rows]
    ys = [1 / r['eh'] for r in rows]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    s = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return 1 / s, (my - s * mx) / s + 0.5


def main(path):
    B = bins(path)
    cum = 0
    print(' n      records     chains   rate   E/bin    cum  len  near%  k_mean k_max')
    for r in B:
        cum += r['eh']
        ch = r['chains']
        ml = sum(i * v for i, v in enumerate(r['vh'])) / ch if ch else 0
        print('%2d %12d %10d %.5f %.4f %.3f %.3f %5.2f %6.2f %4d' % (
            r['n'], r['recs'], ch, ch / r['recs'], r['eh'], cum, ml, 100 * r['near'] / ch if ch else 0,
            r['sumk'] / r['recs'], r['maxk']))
    full = [r for r in B if r['recs'] == 2 ** r['n'] and r['n'] >= 18]
    if len(full) >= 3:
        A, Bc = fit(full)
        print('fit over n = %d..%d: expected hits per doubling = %.3f / (n + %.2f)' % (full[0]['n'], full[-1]['n'], A, Bc))
        worst = max(abs(r['eh'] - A / (r['n'] + Bc)) / r['eh'] for r in full)
        print('largest relative misfit %.2f%%' % (100 * worst))
        n0 = math.log2(B[-1]['recs'] + 2 ** B[-1]['n'])
        for n1 in (40, math.log2(1e13), 63):
            if n1 > n0:
                e = A * math.log((n1 + Bc) / (n0 + Bc))
                print('from 2^%.1f to 2^%.1f records: %.3f expected hits, P(halt) = %.2f' % (n0, n1, e, 1 - math.exp(-e)))


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else '../cpp/state_2p34.txt')
