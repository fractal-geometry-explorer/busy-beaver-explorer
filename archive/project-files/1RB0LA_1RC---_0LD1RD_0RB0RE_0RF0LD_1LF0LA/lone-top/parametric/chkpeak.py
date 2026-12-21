# sanity check of RoundEnd.peak_to_restart against the real run: find the peak RecT (2^N 1 on a bare wall on blank
# tape), predict the next restart's stack, compare with the simulated restart.
from psim import *
def KS(N, x):
    if N == 0: return []
    if N == 1: return [x + 12]
    return KS(N - 1, 2 * 4**N - 3 * N - 8) + [x + 3 * N + 9]
def Z2(N):
    if N == 0: return 0
    if N == 1: return 12
    return 2 * 4**N + Z2(N - 1)
def S3B(ks):
    out = []
    for k in ks[::-1]: out += [[0, k], [1, 6]]
    return out
def norm(runs):
    o = []
    for a, b in runs:
        if b == 0: continue
        if o and o[-1][0] == a: o[-1][1] += b
        else: o.append([a, b])
    return o
if __name__ == '__main__':
    S = first_restart()
    for rnd in range(6):
        found = None
        def hook(S, p):
            global found
            word, d0, tp, zi = p
            if found is None and tp == 'L' and d0 == 1 and word and all(d == 2 for d in word) and zi == 1 and S.L[0][0] == 1:
                N = len(word); x = S.L[0][1] - 2
                Rt = [list(t) for t in S.R[::-1]]
                found = (N, x, Rt)
        res = run_round(S, on_rect=hook)
        if not found: print(rnd, 'no peak of that form'); continue
        N, x, Rt = found
        # zeros available
        z = Rt[0][1] if Rt and Rt[0][0] == 0 else 10**100
        need = Z2(N) + 8
        pred = norm([[0, x + 3 * N - 43], [1, 6]] + S3B(KS(N, x)[:-1]) + [[0, 6], [1, 9], [0, 1], [1, 7]]
                    + ([[0, z - need]] if z < 10**100 else []) + Rt[1:])
        got = norm([list(t) for t in S.R[::-1]][6:])
        print(rnd, res[0], 'N', N, 'x', x, 'zeros', z if z < 10**30 else 'big', '>= Z2+8:', z >= need,
              'match:', pred[:len(got)] == got[:len(pred)] if z < 10**100 else pred == got[:len(pred)], pred[:4], got[:4])
    