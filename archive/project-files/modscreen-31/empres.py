"""Empirical halt-preimage residue screen.
For a model, compute the exact k-step halting preimages B_k (isl) and, for each abstraction alpha (count exact
below T, else its residue mod m), the first k at which alpha(B_k) meets the set of residue cells the real orbit
visits (first N map steps).  'never' up to the computed k means: the orbit's residue cells avoid every state that
halts within k steps -> candidate modular invariant mod m.  A small first k means the orbit keeps visiting
residue classes that contain states a few steps from halting, so no invariant mod m with that T exists."""
import sys, os, json, time
sys.path.insert(0, os.environ.get('HPRE', '/home/user/busy-beaver-explorer/tools/hpre'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import islpy as isl
from hp import load
from absfix import modes_of, alpha_map

def orbit_cells(M, N, al_fn):
    s = M.get('start_py')
    if s is None:
        pts = []; isl.UnionSet(M['start']).foreach_point(lambda p: pts.append(p)); p = pts[0]
        sp = p.get_space(); s = (sp.get_tuple_name(isl.dim_type.set), tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(sp.dim(isl.dim_type.set))))
    cells = set(); n = 0
    while n < N and s not in (None, 'undef'):
        cells.add(al_fn(s)); s = M['py'](s); n += 1
    return cells, n, s

def run(M, mods=(2, 3, 4, 8, 9, 16, 27, 32, 64), Ts=(0, 4), N=3000, kmax=40, tlimit=60, piece_cap=6000):
    U, R, H, gaps, Tg, S0 = load(M)
    modes = modes_of(U)
    Ri = R.reverse(); B = Tg; Bs = [B]; t0 = time.time()
    for k in range(1, kmax + 1):
        Bn = B.union(B.apply(Ri)).coalesce()
        if Bn.is_subset(B): break
        B = Bn; Bs.append(B)
        c = [0]; B.foreach_set(lambda s: c.__setitem__(0, c[0] + s.n_basic_set()))
        if time.time() - t0 > tlimit or c[0] > piece_cap: break
    out = {'name': M['name'], 'k_computed': len(Bs) - 1, 'rows': []}
    for T in Ts:
        for m in mods:
            al_fn = lambda s: (s[0], tuple(x if x < T else T + x % m for x in s[1]))
            cells, n, last = orbit_cells(M, N, al_fn)
            if 'steps' not in out: out['steps'] = n; out['orbit_end'] = str(last) if last in (None, 'undef') else 'running'
            al = alpha_map(modes, lambda mode, i: (T, m))
            O = isl.UnionSet('{ ' + '; '.join('%s[%s]' % (c[0], ','.join(map(str, c[1]))) for c in cells) + ' }')
            first = None
            for k, Bk in enumerate(Bs):
                if not Bk.apply(al).intersect(O).is_empty(): first = k; break
            out['rows'].append({'T': T, 'm': m, 'orbit_cells': len(cells), 'first_k': first})
    return out

if __name__ == '__main__':
    from allmodels import MODELS
    from newmodels import NEW
    ALL = MODELS + NEW
    names = sys.argv[1:]
    for M in ALL:
        if names and not any(M['name'].startswith(x) for x in names): continue
        if 'py' not in M: continue
        r = run(M)
        print(json.dumps(r), flush=True)
