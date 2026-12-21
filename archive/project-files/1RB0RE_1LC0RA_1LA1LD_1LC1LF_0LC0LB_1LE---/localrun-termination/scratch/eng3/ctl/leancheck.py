import json, itertools
import pdsL
c = json.load(open('cert8.json'))
edges = set(tuple(e) for e in c['edges']); bot = set(c['bot'])
ctl = {}
for p, q, d in c['ctl']:
    ctl.setdefault((q, tuple(d)), []).append(p)
out = {}
for (a, b, z) in edges: out.setdefault(a, set()).add((b, z))
def sub(x, y):
    return out.get(x, set()) <= out.get(y, set()) and (x not in bot or y in bot)
ok = True; n = 0
for (q, d), ps in ctl.items():
    for p in ps:
        for (b, x) in out.get(p, ()):
            r = pdsL.RULES.get((q, '1' if b else '0'))
            if r is None: continue
            w, mv, s = r; w = w == '1'; n += 1
            if mv == 'L':
                if x in bot and s != 'C': ok = False; print('bad exit')
                if not any(sub(x, p2) for p2 in ctl.get((s, (w,) + d[:7]), [])): ok = False; print('L fail', q, d, b, x)
            else:
                for cb in (False, True):
                    if not any((d[0], y) in out.get(p2, ()) and (w, x) in out.get(y, ()) for p2 in ctl.get((s, d[1:] + (cb,)), []) for (bb, y) in out.get(p2, ()) if bb == d[0]):
                        ok = False; print('R fail', q, d, b, x, cb)
def accepts(p, l):
    S = {p}
    for a in l: S = {z for y in S for (b, z) in out.get(y, ()) if b == a}
    return bool(S & bot)
for v in itertools.product((False, True), repeat=6):
    d = (True, False) + v
    if not any(accepts(p, [True, True, False, True, False, True, False, True, False]) for p in ctl.get(('B', d), [])):
        ok = False; print('start fail', d)
print(n, 'OK' if ok else 'FAIL')
