import acc2,sys,re,collections
TM=sys.argv[1]; r=[int(c) for c in sys.argv[2]]; R=int(sys.argv[3])
calls=acc2.mk(TM)
for k in range(R): r=calls([1,0]+r,1)
pat=re.compile('[01]100[01]10')
C=collections.Counter()
for u,c in acc2.LOG.items():
    s=''.join(map(str,u))
    if pat.search(s): C[s]+=c
for s,c in C.most_common(): print(c,s)
