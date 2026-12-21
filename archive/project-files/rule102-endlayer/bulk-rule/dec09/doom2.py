from load import *
import itertools, sys, collections, pickle
M=FastModel(MACHINES[0])
def doomed(t,D):
    fr={t}
    for d in range(D):
        nf=set()
        for u in fr:
            U=M.G(u)
            if isinstance(U,str): return (d,U,fmt(u))
            for y in (0,1):
                v=split(U,y)
                if (1,0) in v: nf.add(v)
        fr=nf
        if not fr: return None
    return None
NP=int(sys.argv[1]); D=int(sys.argv[2])
PART=['2','4','6','8','3_0','3_2']
SEAS=[()]+[(a,) for a in (1,3,5,7)] if NP>=3 else [()]+[(a,) for a in (1,3,5,7)]+list(itertools.product((1,3,5,7),repeat=2))
WS=['3 5 1 1_0 1$','7 1 1 1_0 1$','3 1 1 1_0 1$']

res=collections.defaultdict(list)
for lead in ['', '1']:
  for ps in itertools.product(PART,repeat=NP):
    for seas in itertools.product(SEAS,repeat=NP):
      for W in WS:
        words=[lead]
        for p,s in zip(ps,seas):
            words.append(p); words+= [str(x) for x in s]
        t=parse(' '.join(words)+' '+W)
        if len(t)>1 and regular(t[0]) and regular(t[1]): continue
        r=doomed(t,D)
        res[(lead,ps,W)].append((seas, r is not None))
out=collections.Counter()
mixed=[]
for k,v in res.items():
    nd=sum(b for _,b in v)
    cat='none' if nd==0 else ('all' if nd==len(v) else 'some')
    out[cat]+=1
    if cat!='none': mixed.append((k,nd,len(v),[s for s,b in v if b][:4]))
print(out)
for m in mixed: print(m)
pickle.dump(res,open(f'doom2_{NP}_{D}.pkl','wb'))
