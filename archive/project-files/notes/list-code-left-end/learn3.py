import sys, pickle
sys.argv=[sys.argv[0],'M','x',sys.argv[1],sys.argv[2],sys.argv[3],'0','0']+sys.argv[4:]
exec(open('cegar.py').read().split("pk=tag+'.pkl'")[0])
k=int(sys.argv[3]);T=int(sys.argv[4]);Mo=int(sys.argv[5])
def cls(n): return n if n<T else T+(n-T)%Mo
pk=tag+'.pkl'
L,R=pickle.load(open(pk,'rb'))
def feed_partial(D,runs):
    # runs: list (sym,len) far->near; first k runs complete = context
    ctx=tuple((s,cls(l)) for s,l in runs[:k])
    if len(runs)<=k: return
    sym,ln=runs[k]
    st=(ctx,sym,1)
    if st not in D.ids: D.sid(st)
    # we cannot add the entering transition (unknown predecessor). feed rest
    i=D.ids[st]
    rest=[(sym,ln-1)]+runs[k+1:]
    for s2,l2 in rest:
        for t in range(min(l2,T+2*Mo+2)):
            D.addb(i,s2); i=D.tr[(i,s2)]
for line in open(sys.argv[8]):
    if line.startswith('HALT'): continue
    parts=line.split()
    li=parts.index(next(p for p in parts if p.startswith('L'))); ri=parts.index(next(p for p in parts if p.startswith('R')))
    lf=parts[li][1]=='1'; rf=parts[ri][1]=='1'
    lr=[int(x) for x in parts[li+1:ri]]; rr=[int(x) for x in parts[ri+1:]]
    left=[(1 if r>0 else 0,abs(r)) for r in lr]
    right=[(1 if r>0 else 0,abs(r)) for r in rr]
    if lf:
        while left and left[0][0]==0: left.pop(0)
        L.feed(left)
    else: feed_partial(L,left)
    if rf:
        while right and right[0][0]==0: right.pop(0)
        R.feed(right)
    else: feed_partial(R,right)
pickle.dump((L,R),open(pk,'wb'))
print(len(L.inv),len(R.inv))
