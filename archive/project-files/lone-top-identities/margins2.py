# relative positions u/X of every non-law overflow (danger near 1) and min margins, per level, over all logged rounds
import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
from collections import defaultdict
mx=defaultdict(lambda:(0,None)); mn=defaultdict(lambda:(None,None)); cnt=defaultdict(int)
for k,lg in enumerate(L,1):
    for n,Js in runs(lg):
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js))
        if all(4**n-J==u for J,u in zip(Js,uA)) or all(4*J+2*(n+1)-9==b for J,b in zip(Js,uB)): continue
        X=4**n
        for J in Js:
            cnt[n]+=1
            r=(X-J)/X
            if r>mx[n][0]: mx[n]=(r,k)
            if mn[n][0] is None or J-(2*n+5)<mn[n][0]: mn[n]=(J-(2*n+5),k)
for n in sorted(cnt): print(n,'count',cnt[n],'max u/X %.6f (round %s)'%mx[n],'min J-(2n+5) %.3g (round %s)'%(mn[n][0],mn[n][1]))
