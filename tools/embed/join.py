import numpy as np, glob, os, sys, collections, json
dt = np.dtype([('h','<u8'),('t','<u8'),('id','<u4'),('st','u1'),('kind','u1'),('mir','u1'),('side','u1'),('w','<u2'),('span','<u2')])
D = sys.argv[1]
arrs = [np.fromfile(f, dtype=dt) for f in glob.glob(D+'/*.bin')]
A = np.concatenate(arrs); print('events', len(A), file=sys.stderr)
raw = A[A['kind']==1]; dec = A[A['kind']>1]
# index raw by hash
order = np.argsort(raw['h'], kind='stable'); raw = raw[order]
def lookup(hs):
    l = np.searchsorted(raw['h'], hs, 'left'); r = np.searchsorted(raw['h'], hs, 'right'); return l, r
# 1) decoded vs raw (any machine incl. self)
l, r = lookup(dec['h'])
hit = np.nonzero(r > l)[0]
pairs = collections.defaultdict(list)
for i in hit:
    e = dec[i]
    for j in range(l[i], r[i]):
        f = raw[j]
        if f['id'] == e['id'] and f['t'] >= e['t']: continue
        pairs[(int(e['id']), int(f['id']), int(e['kind']), int(e['w']), int(f['mir']))].append(
            (int(e['t']), int(e['st']), int(e['side']), int(f['t']), int(f['st']), int(e['span'])))
out = []
for key, v in pairs.items():
    out.append(dict(M=key[0], N=key[1], k=key[2], w=key[3], mir=key[4], n=len(v), maxspan=max(x[5] for x in v), ex=sorted(v)[:5]))
out.sort(key=lambda d: (-d['maxspan'], -d['n']))
json.dump(out, open(sys.argv[2]+'_dec.json','w'))
print('decoded pairs', len(out), file=sys.stderr)
# 2) raw vs raw cross machine
uh, inv, cnt = np.unique(raw['h'], return_inverse=True, return_counts=True)
multi = np.nonzero(cnt > 1)[0]
starts = np.searchsorted(raw['h'], uh[multi], 'left')
rp = collections.defaultdict(list)
for s0, c in zip(starts, cnt[multi]):
    grp = raw[s0:s0+c]
    ids = set(grp['id'].tolist())
    if len(ids) < 2: continue
    g = [(int(x['id']), int(x['t']), int(x['st']), int(x['mir']), int(x['span'])) for x in grp]
    for a in g:
        for b in g:
            if a[0] < b[0]:
                rp[(a[0], b[0], a[3] ^ b[3])].append((a[1], a[2], b[1], b[2], a[4]))
o2 = []
for key, v in rp.items():
    o2.append(dict(A=key[0], B=key[1], mir=key[2], n=len(v), maxspan=max(x[4] for x in v), first=min(v), last=max(v)))
o2.sort(key=lambda d: (-d['n']))
json.dump(o2, open(sys.argv[2]+'_raw.json','w'))
print('raw pairs', len(o2), file=sys.stderr)
