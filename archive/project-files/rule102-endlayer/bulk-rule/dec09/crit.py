import pickle,collections,sys
res=pickle.load(open(sys.argv[1],'rb'))
EV=('2','4','6','8')
def bad30(lead,ps,seas):
    return [i for i,p in enumerate(ps) if p=='3_0' and not (seas[i]==() and i+1<len(ps) and ps[i+1] in EV)]
C=collections.Counter(); ex=collections.defaultdict(list)
for (lead,ps,W),v in res.items():
    for s,b in v:
        k=(bool(bad30(lead,ps,s)), b)
        C[k]+=1
        if len(ex[k])<6: ex[k].append((lead,ps,s,W))
print(C)
for e in ex[(False,True)]: print('doom w/o bad 3_0', e)
