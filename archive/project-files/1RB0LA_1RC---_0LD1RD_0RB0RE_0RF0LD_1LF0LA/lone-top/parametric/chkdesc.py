# sanity check of RoundEnd.descent_to_restart: the last RecT of a round with counter 2^N 1 whose left side is an
# S2T stack on blank tape (blocks 1^(k+2) 0 11 0, innermost = kl) followed by 1^(x+2); predict the restart stack.
from psim import *
from chkpeak import KS, Z2, S3B, norm
S = first_restart()
for rnd in range(8):
    cands = []
    def hook(S, p):
        word, d0, tp, zi = p
        if tp == 'L' and d0 == 1 and word and all(d == 2 for d in word):
            Lr = [list(t) for t in S.L[:zi]]   # far-left first, up to the base 0-run (excluded)
            # pattern: (1^(k+2) 0 1^2 0)* 1^(x+2)
            ks0 = []; i = 0; ok = True
            while i + 4 <= len(Lr) - 1 and Lr[i][0] == 1 and Lr[i+1] == [0, 1] and Lr[i+2] == [1, 2] and Lr[i+3] == [0, 1]:
                ks0.append(Lr[i][1] - 2); i += 4
            if i == len(Lr) - 1 and Lr[i][0] == 1 and ks0:
                x = Lr[i][1] - 2
                Rt = [list(t) for t in S.R[::-1]]
                cands.append((len(word), x, ks0, Rt))
    res = run_round(S, on_rect=hook)
    if not cands: print(rnd, 'none'); continue
    N, x, ks0, Rt = cands[-1]
    z = Rt[0][1] if Rt and Rt[0][0] == 0 else None   # zeros right of the head cell (the head cell is a 0 too)
    need = Z2(N) + 8
    ksl = ks0[::-1]          # Coq list order: S2T (k :: ks) l = S2T ks l <* block k, so the head of the list is nearest
    kl = ksl[-1]
    pred = norm([[0, kl - 52], [1, 6]] + S3B(KS(N, x) + ksl[:-1]) + [[0, 6], [1, 9], [0, 1], [1, 7]]
                + ([[0, z + 1 - need]] if z is not None else []) + Rt[1:])
    got = norm([list(t) for t in S.R[::-1]][6:])
    m = min(len(pred), len(got))
    d = [j for j in range(m) if pred[j] != got[j]]
    if d: print('   first diff at', d[0], 'pred', pred[d[0]-1:d[0]+3], 'got', got[d[0]-1:d[0]+3], 'z', z)
    print(rnd, res[0], 'N', N, 'x', x, 'blocks', len(ks0), 'zeros ok', z is None or z + 1 >= need, 'match', pred[:m] == got[:m], len(pred), len(got))
