import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
def v4(x):
    if x==0: return 99
    k=0
    while x%4==0: x//=4;k+=1
    return k
for Np in (33,34,69,70,141,142):
  X=4**Np
  for k,lg in enumerate(L,1):
    for n,Js in runs(lg):
        if n!=Np: continue
        us=[X-J for J in Js]
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js))
        if all(u==a for u,a in zip(us,uA)) or all(4*J+2*(n+1)-9==b for J,b in zip(Js,uB)): continue
        print(Np,k,[(v4(u), u%3, round(u/X,4)) for u in us])
