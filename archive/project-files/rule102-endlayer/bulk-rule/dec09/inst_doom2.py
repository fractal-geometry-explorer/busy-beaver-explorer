from inst import *
U=pickle.load(open('inst_real.pkl','rb'))
def doomedpath(t,D):
    if D==0: return None
    G=M.G(t)
    if isinstance(G,str): return [t]
    for y in (0,1):
        v=split(G,y)
        if (1,0) in v:
            p=doomedpath(v,D-1)
            if p: return [t]+p
C=collections.Counter(); first=collections.Counter(); exs={}
for f in sys.argv[1:]:
    res=pickle.load(open(f,'rb'))
    for (lead,ps,W),v in res.items():
        for seas,b in v:
            if not b: continue
            words=[lead]
            for p_,s in zip(ps,seas):
                words.append(p_); words+=[str(x) for x in s]
            t=parse(' '.join(words)+' '+W)
            path=doomedpath(t,8)
            if not path: C['no path']+=1; continue
            hit=None
            for u in path:
                g,ins=ev(u)
                new=sorted(str(x) for x in ins if x not in U)
                if new: hit=('novel',tuple(new),u); break
            if hit is None: C['ALL REAL']+=1; exs.setdefault('ALLREAL',[]).append(fmt(t)); continue
            C['novel']+=1; first[hit[1]]+=1
            exs.setdefault(hit[1],(fmt(t),fmt(hit[2])))
print(C)
for k,v in first.most_common(): print(v,k,exs[k])
print(exs.get('ALLREAL',[])[:5])
