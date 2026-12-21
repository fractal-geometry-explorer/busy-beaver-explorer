import collections, model
s=('A',(7,)); C=collections.Counter()
for r in range(20000):
    while True:
        if s[0]=='R':
            segs,Rb=s[1],s[2]; p,g=segs[-1]
            k=len(Rb)
            cls=('first' if p==0 else 'patch', g>=1, k, tuple(i for i in range(1,k-1) if Rb[i]<2), Rb[0]>=2 if k>1 else Rb[0]>=1, Rb[-1]>=1)
            C[cls]+=1
        s,lab=model.step(s)
        if s is None or s[0]=='A': break
for k,v in sorted(C.items(), key=lambda kv:-kv[1]): print(v,k)
