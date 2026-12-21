import pickle,sys,collections
R=pickle.load(open(sys.argv[1],'rb'))
def isd(x): return isinstance(x,tuple) and len(x)==3
def cut(it):
    return next(i for i,x in enumerate(it) if i>=6 and isd(x) and x[1]>=2**28 and x[2]>=2**28)
cnt=collections.Counter(); seq=[]
for e in R:
    it=e['pre'][0]; c=cut(it); deep = e['blk']>=c
    e['cut']=c; e['deep']=deep
    cnt[(e['rule'],deep)]+=1
    if not deep: seq.append(e['rule'])
print(cnt)
print(''.join({'wall':'W','O-M0':'0','O-M1':'1','drop':'d','carry':'c'}.get(r,'?') for r in seq)[:400])
print(collections.Counter(e['cut'] for e in R))
