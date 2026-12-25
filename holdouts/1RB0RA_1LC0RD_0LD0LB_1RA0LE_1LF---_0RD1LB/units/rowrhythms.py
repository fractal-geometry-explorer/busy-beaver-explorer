"""Rhythms behind any number of far-apart units, when the head starts at one end of the row.
Ordinary units (the closed set without 111 and 000) and, with "long", also 111, 10 to 14 alternating cells, 00 or 0000.
Step 1, as closedset.py: words of length N, closed under one more unit; here with minimal automata, much faster.
Step 2: pass that set through more units until it stays the same (the limit set), then add the first rows one by one until
nothing is new.  The result is closed too and usually much sharper.
usage: python3 rowrhythms.py N L|R usual|long PREFIX     L: the head starts left of the row, as at a left-end visit
writes PREFIXwords.txt (step 1, any stretch of a rhythm allowed) and PREFIXsharp.txt (step 2, rhythms from the start on);
format as for groups4.cpp"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import depth, onebody
from closedset import ONE
CAP = 400000; EDGE = [{0: 1, 2: 2}, {2: 2}, {0: 1}]
def minimal(D):
    """D: list of dicts letter -> state, all states accept, start 0"""
    c = [0] * len(D); k = 1
    while True:
        s = {}; n = [s.setdefault((c[i], tuple(sorted((a, c[y]) for a, y in D[i].items()))), len(s)) for i in range(len(D))]
        if len(s) == k: break
        c, k = n, len(s)
    M = {}
    for i, r in enumerate(D): M[c[i]] = {a: c[y] for a, y in r.items()}
    o = {c[0]: 0}; q = [c[0]]
    for i in q:
        for a in sorted(M[i]):
            if M[i][a] not in o: o[M[i][a]] = len(o); q.append(M[i][a])
    return [{a: o[y] for a, y in sorted(M[i].items())} for i in q]
def grams(A, n):
    """stretches of length n, as numbers in base 4"""
    S = {(0, i) for i in range(len(A))}
    for _ in range(n): S = {(w * 4 + a, y) for w, i in S for a, y in A[i].items()}
    return {w for w, _ in S}
def allowing(F, n):
    """automaton of the rhythms whose stretches of length n are all in F"""
    lev = [set() for _ in range(n)] + [F]
    for l in range(n, 0, -1): lev[l - 1] = {w >> 2 for w in lev[l]} | {w & 4 ** (l - 1) - 1 for w in lev[l]}
    ids = {(l, w): i for i, (l, w) in enumerate((l, w) for l in range(n) for w in lev[l])}
    return minimal([{a: ids[(l + 1, w * 4 + a) if l + 1 < n else (n - 1, (w * 4 + a) & 4 ** (n - 1) - 1)] for a in range(4) if w * 4 + a in lev[l + 1]} for l, w in ids])
def union(A, B):
    ids = {(0, 0): 0}; q = [(0, 0)]; D = []
    for i, j in q:
        row = {}
        for a in range(4):
            y = (None if i is None else A[i].get(a), None if j is None else B[j].get(a))
            if y == (None, None): continue
            if y not in ids: ids[y] = len(ids); q.append(y)
            row[a] = ids[y]
        D.append(row)
    return minimal(D)
def write(D, f): open(f, 'w').write(str(len(D)) + '\n' + '\n'.join(' '.join(str(r.get(a, -1)) for a in range(4)) for r in D) + '\n')
if __name__ == '__main__':
    n, side, kinds, pre = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]; t0 = time.time()
    base = sorted(onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0])
    U = [((c,), (), s, x) for c, s in base for x in range(4) if s == side and c not in ONE]
    if kinds == 'long': U += [((bytes([1, 1, 1]), bytes(z)), (k,), side, x) for k in (10, 12, 14) for z in (2, 4) for x in range(4)]
    F = grams(EDGE, n)
    while True:
        D = allowing(F, n); G = F | grams(depth.level(D, U, CAP), n)
        if G == F: break
        F = G
    assert depth.included(EDGE, D) and depth.included(depth.level(D, U, CAP), D)
    print('head %s, %s units: closed, %d words of length %d, %d states (%.0f s)' % (side, kinds, len(F), n, len(D), time.time() - t0)); write(D, pre + 'words.txt')
    Z = D
    while True:
        Y = depth.level(Z, U, CAP)
        if Y == Z: break
        Z = Y
    S = Z; A = EDGE; k = 0
    while not depth.included(A, S): S = union(S, A); A = depth.level(A, U, CAP); k += 1
    assert depth.included(EDGE, S) and depth.included(depth.level(S, U, CAP), S)
    print('limit set %d states; with the first %d rows: closed, %d states, %d words of length 12 from the start (%.0f s)' % (len(Z), k, len(S), len(depth.words(S, 12)), time.time() - t0)); write(S, pre + 'sharp.txt')
