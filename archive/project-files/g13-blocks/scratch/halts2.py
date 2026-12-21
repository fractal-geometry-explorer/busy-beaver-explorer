import sys, itertools, re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/py')
from classround import table, round_s
from sx import MS
m=sys.argv[1]; N=int(sys.argv[2]); t=table(MS[m])
def comps(n):
    # compositions of n into blocks>=1 with single holes: total cells = sum + (k-1)
    if n==0: yield []; return
    for a in range(1,n+1):
        if a==n: yield [a]
        elif n-a-1>=1:
            for rest in comps(n-a-1): yield [a]+rest
H={}; tot=0
for n in range(1,N+1):
  for bl in comps(n):
    tot+=1
    st='0'.join('1'*b for b in bl)
    k,out=round_s(t,st,10**5)
    if out=='HALT': H.setdefault(n,[]).append(bl)
print(tot)
for n in sorted(H): print(n,len(H[n]),H[n][:8])
