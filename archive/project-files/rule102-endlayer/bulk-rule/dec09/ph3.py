from load import *
import collections
d=pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl','rb'))
C=collections.defaultdict(collections.Counter)
def cls(x):
    m,s=x
    if regular(x): return 'odd'
    if s==3 and m%2==0: return 'even'
    if s==END: return 'last'
    return fmt((x,)) if m<=3 else f"{'E' if m%2==0 else 'O'}_{s}"
for t in d:
    n=len(t)
    # suffix phase: cells from token start to the end of the token before last... use phase of tokens after
    suf=0
    L=[]
    for i in range(n-1,-1,-1):
        x=t[i]
        c=cls(x)
        if c!='last':
            suf=(suf+ph(x))%4
        lm=t[-1][0]
        C[c+('@end' if n-1-i<=5 else '')][(suf, (2*lm-1)%4)]+=1
for k in sorted(C, key=lambda k:-sum(C[k].values()))[:30]:
    print(k, sum(C[k].values()), sorted(C[k].items(),key=lambda kv:-kv[1]))
