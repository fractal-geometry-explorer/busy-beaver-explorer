"""Candidate invariants from the orbit: per mode, the polyhedral hull of the first N orbit points, cut by the residues
of each counter mod m that the orbit shows. Grown by I := hull(I U R(I)) until closed (or a round cap), then checked:
R(I) subset of I, start in I, I disjoint from halt and gaps. Sound when all three hold."""
import islpy as isl, sys, json, time
from hp import load
from allmodels import MODELS

def points(S):
    ps = []; S.foreach_point(lambda p: ps.append(p)); return ps

def orbit_points(R, T, S0, n):
    S = S0; out = [S0]
    for _ in range(n):
        if not S.intersect(T).is_empty(): return out, True
        S = S.apply(R)
        if S.is_empty(): return out, True
        out.append(S)
    return out, False

def hull(U):
    res = isl.UnionSet('{ }')
    sets = []; U.foreach_set(lambda s: sets.append(s))
    for s in sets: res = res.union(isl.UnionSet.from_set(s.polyhedral_hull()))
    return res

def residue_cut(pts, m):
    by = {}
    for P in pts:
        p = points(P)[0]; sp = p.get_space(); nm = sp.get_tuple_name(isl.dim_type.set); d = sp.dim(isl.dim_type.set)
        v = tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(d))
        by.setdefault((nm, d), set()).add(tuple(x % m for x in v))
    parts = []
    for (nm, d), rs in by.items():
        xs = ','.join(f'x{i}' for i in range(d))
        cl = ' or '.join('(' + ' and '.join(f'x{i} mod {m} = {r[i]}' for i in range(d)) + ')' for r in rs)
        parts.append(f'{nm}[{xs}] : {cl}')
    return isl.UnionSet('{ ' + '; '.join(parts) + ' }')

def attempt(M, m, n=150, rounds=15):
    U, R, H, gaps, T, S0 = load(M)
    pts, ended = orbit_points(R, T, S0, n)
    if ended: return {'result': 'orbit ends within %d' % n}
    I = pts[0]
    for P in pts[1:]: I = I.union(P)
    cut = residue_cut(pts, m)
    I = hull(I).intersect(cut).intersect(U).coalesce()
    for r in range(rounds):
        if not I.intersect(T).is_empty(): return {'result': 'meets target', 'round': r}
        N = I.apply(R)
        if N.is_subset(I): return {'result': 'INVARIANT', 'round': r, 'I': str(I)}
        I = hull(I.union(N)).intersect(cut).intersect(U).coalesce()
    return {'result': 'not closed', 'rounds': rounds}

def _w(M, m, q):
    try: q.put(attempt(M, m))
    except Exception as e: q.put({'result': 'error ' + repr(e)[:100]})

def timed(M, m, secs=25):
    import multiprocessing as mp
    q = mp.Queue(); p = mp.Process(target=_w, args=(M, m, q)); p.start(); p.join(secs)
    if p.is_alive(): p.terminate(); return {'result': 'timeout'}
    return q.get() if not q.empty() else {'result': 'error'}

if __name__ == '__main__':
    names = sys.argv[1:] or [m['name'] for m in MODELS]
    out = {}
    for nm in names:
        M = [x for x in MODELS if x['name'] == nm][0]
        rs = []
        for m in (1, 2, 3, 4, 6, 8, 12):
            t = time.time()
            r = timed(M, m)
            r.update(m=m, secs=round(time.time() - t, 1)); rs.append(r)
            if r['result'] == 'INVARIANT': print('!!!', nm, r, flush=True)
        out[nm] = rs
        print(nm, [(r['m'], r['result'][:14]) for r in rs], flush=True)
    json.dump(out, open('results/hullinv.json', 'w'), indent=1)
