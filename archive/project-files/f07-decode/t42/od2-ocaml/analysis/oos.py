import sys,collections,os,io,contextlib;sys.path.insert(0,'/tmp/bc/ex')
with contextlib.redirect_stdout(io.StringIO()):
    from absall import *
print('rounds',len(R))
cut=int(os.environ.get('CUT','200'))
def keyg(n,j): return (ag(n,j)[0],A[n][j]['x']%2,A[n][j-1]['x']%2)
train=collections.defaultdict(list)
res=collections.Counter(); newkeys=collections.Counter()
for n in range(len(R)-1):
    for j in list(A[n]):
        if j in G[n] and j+1 in G[n+1] and j-1 in A[n]:
            g0,v0=ag(n,j); g1,v1=ag(n+1,j+1); k=keyg(n,j)
            if n<cut: train[k].append((g1,v0,v1))
            else:
                if k not in train: newkeys[k]+=1; continue
                ok = all(g==g1 for g,_,_ in train[k][:1])
                # value: abs or rel consistent with first training case
                g,tv0,tv1=train[k][0]
                for i,b in enumerate(v1):
                    if i>=len(tv1): ok=False; break
                    if b!=tv1[i] and not (v0 and tv0 and b-v0[0]==tv1[i]-tv0[0]): ok=False
                res[ok]+=1
print('test',res,'unseen keys',sum(newkeys.values()),dict(newkeys))
for nm,kf,vf,cond in [('eaten',lambda n,j:(ag(n,j+1)[0],A[n][j+1]['x']%2), lambda n,j:A[n][j]['d'], lambda n,j: j+1 in G[n] and j+1 in A[n]),
                      ('loss',lambda n,j:(A[n][j]['x']%2,A[n][j+1]['x']%2,ag(n,j+1)[0]), lambda n,j:A[n][j]['x']//2-cnt(n+1,j+1), lambda n,j: j>=1 and j+1 in A[n] and cnt(n+1,j+1) is not None)]:
    tr={}; r=collections.Counter(); un=0
    for n in range(len(R)-1):
        for j in list(A[n]):
            try:
                if not cond(n,j): continue
                k=kf(n,j); v=vf(n,j)
            except KeyError: continue
            if n<cut: tr.setdefault(k,v)
            elif k in tr: r[tr[k]==v]+=1
            else: un+=1
    print(nm,'test',r,'unseen',un)
print('max level', max(max(a) for a in A if a), 'top count digits', len(str(max(max(v['x'] for v in a.values()) for a in A if a))))
