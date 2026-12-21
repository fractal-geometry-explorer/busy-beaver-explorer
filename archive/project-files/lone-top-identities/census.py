import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
from collections import defaultdict
from math import log10
def lg10(x): return x.bit_length()*0.30103 if x>10**300 else log10(max(x,1))
first=defaultdict(lambda:None); last=defaultdict(int); cnt=defaultdict(int); worst=defaultdict(lambda:(1e9,None))
for k,lg in enumerate(L,1):
    for n,Js in runs(lg):
        if first[n] is None: first[n]=k
        last[n]=k; cnt[n]+=1
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js)); X=4**n
        for i,J in enumerate(Js):
            if (X-J==uA[i]) or (4*J+2*(n+1)-9==uB[i]): continue
            m=min(lg10(J-(2*n+5)),lg10(X-J))
            if m<worst[n][0]: worst[n]=(m,k)
for n in sorted(cnt): print(n,'rounds',first[n],'..',last[n],'passes',cnt[n],'min log10 margin of non-law entries %.1f (round %s)'%worst[n])
