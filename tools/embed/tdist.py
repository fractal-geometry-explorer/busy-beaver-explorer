import itertools
def parse(m):
    return [[part[3*r:3*r+3] for r in range(2)] for part in m.split('_')]
def dist(a, b):
    A, B = parse(a), parse(b); best = 99
    for mir in (0, 1):
        for p in itertools.permutations(range(6)):
            # rename b's state p[i] -> i
            inv = {p[i]: i for i in range(6)}
            d = 0
            for i in range(6):
                for r in range(2):
                    x = A[i][r]; y = B[p[i]][r]
                    if y[0] == '-' or x[0] == '-':
                        d += (x[0] != y[0]); continue
                    mv = y[1] if not mir else {'L': 'R', 'R': 'L'}[y[1]]
                    y2 = y[0] + mv + 'ABCDEF'[inv[ord(y[2]) - 65]]
                    d += (x != y2)
                if d >= best: break
            best = min(best, d)
    return best
