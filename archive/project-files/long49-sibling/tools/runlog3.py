import acc2,sys,re,collections
TM=sys.argv[1]; r=[int(c) for c in sys.argv[2]]; R=int(sys.argv[3])
calls=acc2.mk(TM)
for k in range(R): r=calls([1,0]+r,1)
pat=re.compile('[01]100[01]10')
for u,lst in acc2.KLOG.items():
    s=''.join(map(str,u))
    if pat.search(s):
        for K,J,v in lst: print(s,'K=',K if K<10**6 else 'big%d'%(K%64),'J=',J if J<10**6 else 'big','->',''.join(map(str,v)))
