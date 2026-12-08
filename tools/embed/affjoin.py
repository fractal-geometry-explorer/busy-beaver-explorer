import numpy as np, glob, sys, collections, json
dt = np.dtype([('h','<u8'),('t','<u8'),('id','<u4'),('st','u1'),('mir','u1'),('side','u1'),('pad','u1'),('l0','<u4'),('g','<u4'),('nruns','<u4')])
A = np.concatenate([np.fromfile(f, dtype=dt) for f in glob.glob(sys.argv[1] + '/*.bin')])
print('events', len(A), file=sys.stderr)
A = A[np.argsort(A['h'], kind='stable')]
u, idx, cnt = np.unique(A['h'], return_index=True, return_counts=True)
pairs = collections.defaultdict(list)
for s0, c in zip(idx[cnt > 1], cnt[cnt > 1]):
    g = A[s0:s0 + c]
    if len(set(g['id'].tolist())) < 2 or c > 200: continue
    for x in g:
        for y in g:
            if x['id'] < y['id']:
                same = bool(x["l0"] == y["l0"] and x["g"] == y["g"])
                pairs[(int(x['id']), int(y['id']), int(x['mir'] ^ y['mir']), same)].append(
                    (int(x['t']), int(y['t']), int(x['l0']), int(x['g']), int(y['l0']), int(y['g']), int(x['nruns'])))
out = [dict(A=k[0], B=k[1], mir=k[2], same=k[3], n=len(v), maxruns=max(z[6] for z in v), first=min(v), last=max(v)) for k, v in pairs.items()]
out.sort(key=lambda d: -d['n'])
json.dump(out, open(sys.argv[2], 'w'))
print('pairs', len(out), 'non-identity', sum(1 for d in out if not d['same']), file=sys.stderr)
