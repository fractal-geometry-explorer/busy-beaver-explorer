import re, islpy as isl, itertools, random, sys
from models import MODELS
def pts(U, R=12):
    out = []
    for name_dims in str(U).strip('{} ').split(';'):
        pass
    return out
def tup(name, vals): return isl.UnionSet('{ %s[%s] }' % (name, ','.join(map(str, vals))))
def img(Rel, H, s):
    S = tup(*s)
    if not S.intersect(H).is_empty(): return 'H'
    T = S.apply(Rel)
    if T.is_empty(): return 'undef'
    ps = []
    T.foreach_point(lambda p: ps.append(p))
    assert len(ps) == 1, (s, str(T))
    p = ps[0]; sp = p.get_space()
    nm = sp.get_tuple_name(isl.dim_type.set); d = sp.dim(isl.dim_type.set)
    return (nm, tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(d)))
bad = 0
for M in MODELS:
    if len(sys.argv) > 1 and M['name'] not in sys.argv[1:]: continue
    Rel = isl.UnionMap(M["rel"]); H = isl.UnionSet(M["halt"]); U = isl.UnionSet(M["universe"])
    # enumerate universe points in a box
    box = []
    for part in str(U).strip().strip('{}').split(';'):
        mm = re.match(r'\s*(\w+)\[([^\]]*)\]', part); box.append((mm.group(1), len(mm.group(2).split(','))))
    n = 0; err = 0
    for nm, d in box:
        rng = range(0, 14 if d <= 2 else (9 if d == 3 else 6))
        for v in itertools.product(rng, repeat=d):
            if tup(nm, v).intersect(U).is_empty(): continue
            want = M['py']((nm, v)); got = img(Rel, H, (nm, v))
            if want is None: want = 'H'
            if want != got:
                err += 1
                if err <= 5: print('  MISMATCH', M['name'], nm, v, 'py', want, 'isl', got)
            n += 1
    # orbit agreement from start
    sp = []; isl.UnionSet(M["start"]).foreach_point(lambda p: sp.append(p))
    p = sp[0]; s = (p.get_space().get_tuple_name(isl.dim_type.set), tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(p.get_space().dim(isl.dim_type.set))))
    steps = 0
    for steps in range(60):
        w = M['py'](s); g = img(Rel, H, s)
        if (w or 'H') != g: print('  ORBIT MISMATCH', M['name'], s, w, g); err += 1; break
        if w is None or w == 'undef': break
        s = w
        if max(s[1]) > 10**6: break
    print(('OK ' if err == 0 else 'BAD'), M['name'], 'points', n, 'orbit steps', steps, 'single-valued', Rel.is_single_valued())
    bad += err
print('total mismatches', bad)
