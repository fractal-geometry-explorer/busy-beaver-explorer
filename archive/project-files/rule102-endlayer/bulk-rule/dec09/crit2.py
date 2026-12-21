import pickle,collections,sys
res=pickle.load(open(sys.argv[1],'rb'))
EV=('2','4','6','8')
def viol(lead,ps,seas):
    v=[]
    for i,p in enumerate(ps):
        if p!='3_0': continue
        if seas[i]==() and i+1<len(ps) and ps[i+1] in EV: continue
        prev = seas[i-1][-1] if i>0 and seas[i-1] else (None if i>0 else (1 if lead=='1' else 'front'))
        if prev==1: continue
        if prev=='front': v.append('front'); continue
        v.append('x')
    return v
C=collections.Counter(); ex=collections.defaultdict(list)
for (lead,ps,W),v in res.items():
    for s,b in v:
        vi=viol(lead,ps,s)
        k=(tuple(sorted(set(vi))), b); C[k]+=1
        if len(ex[k])<4: ex[k].append((lead,ps,s,W))
for k in sorted(C,key=str): print(k,C[k], ex[k][:3] if k[1] else '')
