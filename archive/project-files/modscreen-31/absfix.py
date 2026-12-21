"""Symbolic residue abstraction of a Lean halts-iff map (sound; isl).
alpha: each count x_i -> x_i if x_i < T_i, else T_i + (x_i mod M_i).  The abstract relation
A = alpha^-1 ; R ; alpha is a finite relation on a box; reachable sets are computed as Presburger sets, so
moduli like 2^20 cost no more than 2^4 when the reachable set has a short description.
Closed = forward-reachable abstract set from alpha(start) misses alpha(target) (target = halt + uncovered states).
"""
import sys, os, time, re, json
sys.path.insert(0, os.environ.get('HPRE', '/home/user/busy-beaver-explorer/tools/hpre'))
import islpy as isl
from hp import load

def modes_of(U):
    out = {}
    def f(s):
        sp = s.get_space(); out[sp.get_tuple_name(isl.dim_type.set)] = sp.dim(isl.dim_type.set)
    U.foreach_set(f); return out

def alpha_map(modes, TM):
    """TM: function (mode, i) -> (T, M). M = 1 abstracts the class x >= T to a single cell."""
    parts = []
    for mode, d in modes.items():
        xs = [f'x{i}' for i in range(d)]; as_ = [f'a{i}' for i in range(d)]
        cons = []
        for i in range(d):
            T, M = TM(mode, i)
            if M == 0:   # exact coordinate (no abstraction)
                cons.append(f'a{i} = x{i}')
            else:
                cons.append(f'((x{i} < {T} and a{i} = x{i}) or (x{i} >= {T} and a{i} = {T} + (x{i} mod {M})))')
        parts.append('%s[%s] -> %s[%s] : %s' % (mode, ','.join(xs), mode, ','.join(as_), ' and '.join(cons) or 'true'))
    return isl.UnionMap('{ ' + '; '.join(parts) + ' }')

def pieces(S):
    c = [0]; S.foreach_set(lambda s: c.__setitem__(0, c[0] + s.n_basic_set())); return c[0]

def screen(M, TM, kmax=400, tlimit=120, piece_cap=3000, direction='fwd'):
    U, R, H, gaps, Tg, S0 = load(M)
    modes = modes_of(U)
    al = alpha_map(modes, TM)
    A = al.reverse().apply_range(R).apply_range(al).coalesce()
    aT = Tg.apply(al).coalesce(); aS = S0.apply(al)
    t0 = time.time()
    if direction == 'fwd':
        X, F, Bad = aS, A, aT
    else:
        X, F, Bad = aT, A.reverse(), aS
    for k in range(kmax):
        if not X.intersect(Bad).is_empty():
            return {'res': 'meets', 'k': k, 'pieces': pieces(X), 'secs': round(time.time()-t0, 1)}
        Xn = X.union(X.apply(F)).coalesce()
        if Xn.is_subset(X):
            return {'res': 'CLOSED', 'k': k, 'pieces': pieces(X), 'secs': round(time.time()-t0, 1), 'set': str(X)[:4000]}
        X = Xn
        if time.time() - t0 > tlimit: return {'res': 'time', 'k': k, 'pieces': pieces(X)}
        if pieces(X) > piece_cap: return {'res': 'pieces', 'k': k, 'pieces': pieces(X)}
    return {'res': 'kmax', 'k': kmax, 'pieces': pieces(X)}

if __name__ == '__main__':
    from allmodels import MODELS
    name, T, Mod = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    M = [m for m in MODELS if m['name'].startswith(name)][0]
    print(screen(M, lambda mode, i: (T, Mod), direction=(sys.argv[4] if len(sys.argv) > 4 else 'fwd')))
