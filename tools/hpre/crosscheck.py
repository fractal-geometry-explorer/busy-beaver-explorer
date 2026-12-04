import islpy as isl, glob, os
from allmodels import _LM
from models import MODELS
from rsys2isl import convert, NotPresburger
def pt(S):
    ps = []; S.foreach_point(lambda p: ps.append(p))
    if not ps: return None
    p = ps[0]; sp = p.get_space()
    return tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(sp.dim(isl.dim_type.set)))
def orbit(M, n=150):
    R = isl.UnionMap(M['rel']).intersect_domain(isl.UnionSet(M['universe'])); H = isl.UnionSet(M['halt'])
    S = isl.UnionSet(M['start']); seq = []
    for _ in range(n):
        seq.append(pt(S))
        if not S.intersect(H).is_empty(): seq.append('HALT'); break
        S = S.apply(R)
        if S.is_empty(): seq.append('GAP'); break
    return seq
mine = {m['name']: m for m in MODELS}
for p in sorted(glob.glob(os.path.join(_LM, '*.json'))):
    try: T = convert(p)
    except NotPresburger: continue
    if T['name'] not in mine: continue
    a, b = orbit(mine[T['name']]), orbit(T)
    # compare as value tuples (the bool flag / mode may be encoded differently)
    same = [tuple(x) if isinstance(x, tuple) else x for x in a] == [tuple(x) if isinstance(x, tuple) else x for x in b]
    print('SAME ' if same else 'DIFF ', T['name'], len(a), len(b), '' if same else (a[:4], b[:4]))
