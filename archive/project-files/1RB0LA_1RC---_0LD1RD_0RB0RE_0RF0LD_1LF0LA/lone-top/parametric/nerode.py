import pickle,itertools,sys
S=pickle.load(open(sys.argv[1],'rb')); L=int(sys.argv[2])
A=['m','0','1','2','3','P0','P2','PM','F4']
P=3
suf=[()]+[s for k in range(1,L-P+1) for s in itertools.product(A,repeat=k)]
def res(w): return frozenset(s for s in suf if len(w)+len(s)<=L and w+s in S)
classes={}; rep={}
for k in range(0,P+1):
    for w in itertools.product(A,repeat=k):
        if k>0 and w not in S: continue
        r=res(w)
        if r not in classes: classes[r]=len(classes); rep[classes[r]]=w
print(len(classes),'classes')
for r,i in classes.items(): print(i,rep[i])
# transitions on reps
for i,w in rep.items():
    tr={}
    for a in A:
        w2=w+(a,)
        if w2 in S or (len(w)==0 and w2 in S):
            r=res(w2) if len(w2)<=P else None
            tr[a]=classes.get(r,'?') if r is not None else '>'
    print(i,' '.join(w),tr)
