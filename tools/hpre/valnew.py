"""py vs isl on a box and along the orbit, for the new models (same check as tools/hpre/validate.py)."""
import islpy as isl, itertools, re, sys
from newmodels import NEW
def isl_next(R, s):
    t, v = s
    S = isl.UnionSet('{ %s[%s] }' % (t, ','.join(map(str, v))))
    img = S.apply(R); pts = []
    img.foreach_point(lambda p: pts.append(p))
    out = []
    for p in pts:
        sp = p.get_space(); n = sp.dim(isl.dim_type.set)
        out.append((sp.get_tuple_name(isl.dim_type.set), tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(n))))
    return out
for M in NEW:
    R = isl.UnionMap(M['rel']); H = isl.UnionSet(M['halt']); U = isl.UnionSet(M['universe'])
    modes = {}
    U.foreach_set(lambda s: modes.__setitem__(s.get_space().get_tuple_name(isl.dim_type.set), s.get_space().dim(isl.dim_type.set)))
    bad = n = 0
    pts = []
    for t, d in modes.items():
        B = 9 if d <= 2 else (6 if d == 3 else 4)
        pts += [(t, v) for v in itertools.product(range(B), repeat=d)]
    s = M['start_py']
    for i in range(300):
        pts.append(s); s = M['py'](s)
        if s is None or s == 'undef': break
    for s in pts:
        inU = not U.intersect(isl.UnionSet('{ %s[%s] }' % (s[0], ','.join(map(str, s[1]))))).is_empty()
        if not inU: continue
        n += 1; p = M['py'](s); im = isl_next(R, s)
        inH = not H.intersect(isl.UnionSet('{ %s[%s] }' % (s[0], ','.join(map(str, s[1]))))).is_empty()
        ok = (p is None and inH and not im) or (p not in (None, 'undef') and im == [p] and not inH) or (p == 'undef' and not im and not inH)
        if not ok:
            bad += 1
            if bad < 4: print('  MISMATCH', s, p, im, inH)
    print(M['name'], n, 'points', bad, 'mismatches', 'orbit ends' if s in (None, 'undef') else '')
