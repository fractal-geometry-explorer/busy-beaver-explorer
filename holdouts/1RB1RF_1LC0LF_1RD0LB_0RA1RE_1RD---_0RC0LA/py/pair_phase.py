"""Phase table for the pair values of lean/Clock.lean, part 5.

A pair of neighbouring counter digits (states a b c d f) with g W's between them.  A carry reaching the nearer
digit X: b -> c or (eating a wall) b -> f stop; c -> d stops; d -> a passes; a -> b passes and leaves a W behind
(g + 1); f -> b passes and leaves a wall behind (no W).  When X passes, the farther digit Y gets the carry: b -> c
eats a W (g - 1), b -> f eats a wall, the rest as for X.  We look for ph with 8 g + ph rising by at least 1 per
carry reaching X, except a wall-eating step (X or Y b -> f), which may cost up to C.  The longest-path relaxation
finds the least ph; it exists for C = 4.
"""
S = 'abcdf'
XM = {'a': [('b', 1, True, 0)], 'b': [('c', 0, False, 0), ('f', 0, False, 1)], 'c': [('d', 0, False, 0)],
      'd': [('a', 0, True, 0)], 'f': [('b', 0, True, 0)]}
YM = {'a': [('b', 0, 0)], 'b': [('c', -1, 0), ('f', 0, 1)], 'c': [('d', 0, 0)], 'd': [('a', 0, 0)], 'f': [('b', 0, 0)]}


def edges(C, M=8):
    E = []
    for sx in S:
        for sy in S:
            for nx, dx, ps, wx in XM[sx]:
                if not ps:
                    E.append(((sx, sy), (nx, sy), M * dx - 1 + C * wx))
                else:
                    for ny, dy, wy in YM[sy]:
                        E.append(((sx, sy), (nx, ny), M * (dx + dy) - 1 + C * (wx + wy)))
    return E


def table(C):
    g = {(x, y): 0 for x in S for y in S}
    for _ in range(500):
        ch = False
        for u, v, w in edges(C):
            if g[v] < g[u] - w:
                g[v] = g[u] - w
                ch = True
        if not ch:
            return g
    return None


if __name__ == '__main__':
    C = next(c for c in range(30) if table(c))
    print('C =', C)
    for (x, y), v in sorted(table(C).items()):
        print(x, y, v)
